(in-package #:logic-backend-datalog)

;;; The default logic-protocol backend: pure Lisp, no dependencies.
;;;
;;; Normative for L0 (the brief's locked decisions plus this contract), and
;;; PERFORMANCE for 0.2.0 (issues #4 and #5):
;;;
;;; - EVALUATION. Bottom-up, stratum by stratum in the order of
;;;   LOGIC-PROTOCOL:STRATIFY over the program's :NORMAL rules. Within a
;;;   stratum, semi-naive: each round joins at least one literal against the
;;;   previous round's new facts only. Body literals may be reordered for
;;;   evaluation (positive atoms first as they bind variables, = as soon as one
;;;   side is bound, negations and other built-ins as soon as all their
;;;   variables are bound); the semantics never depend on the written order.
;;;   Facts are indexed by relation and by every argument position (I2), so a
;;;   ground lookup does not scan the relation. PERFORMANCE says how the
;;;   default evaluator orders a body and runs a stratum.
;;;
;;; - INCREMENTAL MAINTENANCE. Additions: semi-naive from the added facts
;;;   (the new base facts, or for ADD-RULES the new rules' first derivations).
;;;   Retractions: DRed (delete and re-derive; Gupta, Mumick, Subrahmanian
;;;   1993): (1) over-delete every fact with a derivation that uses a deleted
;;;   fact, transitively, stratum by stratum; (2) re-derive the over-deleted
;;;   facts that still have a derivation from what remains; (3) propagate the
;;;   re-derived facts semi-naively. Negation crosses strata: a deletion in a
;;;   lower stratum can add facts above it (through (not …)) and an addition
;;;   can delete them; each stratum is maintained after the ones below it, with
;;;   both its insertions and its deletions. One UPDATE runs its retractions and
;;;   assertions as one change; the returned delta is the net model change.
;;;
;;;   Why DRed and not counting: counting keeps a derivation count per fact,
;;;   which is only correct for non-recursive rules. Recursive programs (every
;;;   closure, the L1 layers, the L3 dependencies) need DRed or the
;;;   recursive-counting variants, and DRed is the simplest of those that also
;;;   handles stratified negation, with no extra state per fact. The brief
;;;   locks it.
;;;
;;; - COST (the reason the algorithm is incremental, tested in
;;;   tests/incremental-cost-test.lisp). An UPDATE that touches K facts of the
;;;   model charges O(K × body matches per fact), not O(|model|): one input
;;;   field in an L3 form, or one request asserted in L1, costs about what it
;;;   changes. Since 0.2.0 a bulk change also costs what it changes: loading
;;;   facts into a program that already has its rules costs about what adding
;;;   the rules to the loaded facts costs, and retracting a batch about what
;;;   asserting it costs (tests/perf-test.lisp).
;;;
;;; - PERFORMANCE (0.2.0). Two evaluators behind the internal switch
;;;   *STRATEGY*: :AUTO, the default, and :REFERENCE, the 0.1.0 evaluator
;;;   kept unchanged as the oracle (alist bindings, %PICK at every search
;;;   step, one %SOLVE-FROM per changed fact and literal, EXPLAIN heights by
;;;   re-solving every rule at every height). Both give the same model, every
;;;   delta, every proof and every why-not trace, on any program and any
;;;   sequence of calls (tests/equivalence-test.lisp, random stratified
;;;   programs and random batches). Both charge per BUDGET; the counts may
;;;   differ, since :AUTO finds fewer duplicate derivations. Both write
;;;   through the logged mutators (I3). Under :AUTO:
;;;
;;;   P1 COMPILED RULES (#5). Each rule is compiled once, on first use:
;;;      variables numbered, bindings in a SIMPLE-VECTOR indexed by variable
;;;      number (NIL is unbound: it is never a constant), every literal's
;;;      arguments as constants or variable numbers. Evaluation follows a
;;;      plan (P2) that fixes where each variable is bound, so a step knows
;;;      which argument positions are bound and picks its index bucket
;;;      directly; there is no ASSOC, no undo (a later step overwrites its
;;;      own slots) and no choice of the next literal at run time.
;;;
;;;   P2 JOIN ORDER. A plan takes built-ins and negations as soon as their
;;;      variables are bound and = as soon as one side is; then the atom
;;;      with the fewest expected candidates: a ground lookup first, then an
;;;      atom sharing a bound variable, then the rest, each group by the size
;;;      of what the atom reads (its relation in the view, a delta, the index
;;;      bucket of a constant argument), written order last. So no body
;;;      starts from a large table with no argument bound while a smaller
;;;      atom is available, and a delta is joined where it is cheapest. Plans
;;;      that run once per call (full solves, set-at-a-time rounds, queries,
;;;      ticks, EXPLAIN levels) use the sizes of that moment; the per-fact
;;;      seed plans are static.
;;;
;;;   P3 SET-AT-A-TIME MAINTENANCE (#4). The over-delete and the insert phase
;;;      of a stratum S (see "Maintenance" below) each choose a mode from
;;;      their input delta D: per relation R, the facts the phase starts
;;;      from. Over-delete: S's retracted base facts, the net removals of the
;;;      lower relations S's rules read positively, the net additions of
;;;      those they read under NOT. Insert: S's asserted and re-derived facts,
;;;      the new rules' first derivations, the net additions of lower
;;;      relations read positively, the net removals of those under NOT.
;;;      SET-AT-A-TIME when for some R, |D_R| >= *SET-AT-A-TIME-MINIMUM*
;;;      (default 256) or |D_R| >= *SET-AT-A-TIME-RATIO* (default 1/4) × |R|,
;;;      |R| being R's facts in the model as the phase decides, plus those of
;;;      D_R that are not in it; a NIL threshold does not apply. Otherwise
;;;      PER-FACT: the 0.1.0 worklist (one seed per fact and literal) on
;;;      compiled rules. *MODE-HOOK*, when set, hears (S PHASE MODE) for each
;;;      phase with a non-empty D. Set-at-a-time runs semi-naive rounds:
;;;      round 0 joins each delta, indexed like a relation, once per body
;;;      literal that reads it; round k+1 joins what round k produced, which
;;;      enters the model when round k ends. In insert rounds a derivation
;;;      is found once per round, not once per new premise: for a delta at
;;;      literal i, the earlier literals that read a delta of the same round
;;;      read the model without it (so a bulk load joins each derivation once,
;;;      as a full solve does). Re-derive stays per fact: it is an existence
;;;      check with the head bound.
;;;
;;;   P4 OLD VIEW. :OLD reads the call's net removals through an index like
;;;      the model's, so an over-delete lookup costs what a :NEW lookup costs
;;;      (0.1.0 appends every removed fact of the relation to each lookup,
;;;      which makes a bulk retraction under a higher stratum quadratic).
;;;
;;;   P5 EXPLAIN HEIGHTS. Least heights are computed only for the positive
;;;      cone of the explained fact's relation (the relations its rules read
;;;      through positive atoms, transitively; negations read the model) and
;;;      kept, with the cone they cover, until the next write. Level k is
;;;      semi-naive: for each positive literal, the facts of height exactly
;;;      k-1 there, the earlier literals reading height <= k-2 and the later
;;;      ones <= k-1. Proofs and why-not traces are then chosen as before.
;;;
;;;   P6 INDEX MEMORY (shared state, so under both evaluators). Per
;;;      argument position an RTAB has a value table (value -> bucket),
;;;      built on the first lookup that needs it (0.8.0, #20: most
;;;      positions of most relations are never probed) and then kept up to
;;;      date by every insert and remove. A bucket is a list of facts up to
;;;      +BUCKET-LIST-LIMIT+, then an EQUAL table (removal stays cheap). A
;;;      reader may build a value table on a shared state: it builds a
;;;      complete one privately and publishes it (%BUILD-POSITION), so a
;;;      race only builds it twice. Tables made per delta or per round
;;;      start with a few entries. (0.1.0 kept one EQUAL table per
;;;      (POSITION . VALUE): about 1 GB per 40k facts of distinct arguments
;;;      on ECL, whose default table holds 1024 entries.)
;;;
;;;   P7 FRESH LOAD (0.8.0, #20). An UPDATE that only asserts, into a state
;;;      whose model holds at most as many facts in the relations the new
;;;      facts reach as there are new facts (a rules-only or empty program,
;;;      a COPY-PROGRAM of one, or an :ASSUME overlay over one), rebuilds
;;;      those relations from scratch: new RTABs (presized from the base
;;;      facts and from the size each head relation had the last time,
;;;      DSTATE-SIZES), the base facts, then each stratum's rules over the
;;;      model and semi-naive rounds over what each round added. No DRed
;;;      bookkeeping (*CHANGE*, the undo log, phase modes): the stratified
;;;      fixpoint is unique, so the model is the one maintenance gives, and
;;;      the delta is the difference between the old and the new RTABs.
;;;      %FRESH-UPDATE restores the old RTABs and BASE on a non-local exit.
;;;      An :ASSUME overlay builds no copies of the parent's RTABs it would
;;;      discard, and keeps its assumed facts in a list until a call needs
;;;      its BASE table (%BASE): a query never does.
;;;
;;;   The benchmarks are soft tests with ratio bounds under the speedups a
;;;   throwaway reference implementation measured on SBCL and on ECL (see
;;;   the PR): 5k facts × 20 rules; a three-relation join starting at a large
;;;   unbound table; EXPLAIN of a height-4 fact; 40 rules of 20 variables
;;;   and 8 atoms over 5k facts; a bulk retraction.
;;;
;;; - BUDGET. Call LOGIC-PROTOCOL:CHARGE-BUDGET once per derivation (a rule
;;;   body match that produces a head fact, new or not), once per fact
;;;   over-deleted and once per fact re-derived, and once per answer in
;;;   BACKEND-QUERY. During a query, keep
;;;   (BUDGET-METER-PARTIAL-FUNCTION METER) returning the answers so far.
;;;
;;; - TRANSACTIONS. BACKEND-ADD-RULES, BACKEND-UPDATE and BACKEND-TICK leave
;;;   the state as before the call on a non-local exit (an undo log, or work
;;;   on a copy that is installed at the end).
;;;
;;; - THREADS AND :ASSUME (0.3.0). BACKEND-ASSUME makes a copy-on-write
;;;   overlay (see ":ASSUME" below), so a query with :ASSUME costs about the
;;;   relations its facts reach, and never writes the program's state. Reads
;;;   write no shared state: rules are compiled when installed, each plan
;;;   run fills its own lookup keys (%RUN-SCRATCH, 0.4.1), and the EXPLAIN
;;;   caches and value tables (P6) are published whole (%PUBLISH). The P7
;;;   size hints are fixnums in cells made when rules are installed; any
;;;   value a racing reader writes is a valid hint. So any number of
;;;   threads may read one state while no write runs (logic-protocol's
;;;   contract). BACKEND-COPY-STATE (COPY-PROGRAM, logic-protocol 0.8) is a
;;;   read too: the copy shares the rule slots and compiled rules.
;;;
;;; - TIME STEPS (Dedalus, :NEXT rules). BACKEND-TICK reads the :NEXT rules'
;;;   bodies against the current model, makes their heads the new base facts
;;;   (all other base facts go), and maintains the model incrementally from
;;;   the old base set to the new one (the base change is an ordinary
;;;   retract + assert). :NEXT rules take no part in stratification.
;;;
;;; - EXPLAIN. Proofs and why-not traces exactly as logic-protocol's
;;;   model.lisp defines them (least height, rule order, premise order). The
;;;   backend may compute heights on demand from the model; it need not store
;;;   derivations. Under :AUTO, P5.
;;;
;;; - AGGREGATES (0.7.0, logic-protocol 0.7 :AGGREGATES). An aggregate
;;;   literal is evaluated as a filter once its group variables are bound:
;;;   its LITs are solved over the model (the relations they read are in
;;;   lower strata, so final), the distinct local bindings folded, and the
;;;   result bound or compared. Its LITs read :OLD under :OLD and the model
;;;   otherwise, as a negation does. Maintenance is per rule: when a
;;;   relation read inside an aggregate of a rule of stratum S has any net
;;;   change, the over-delete phase of S takes every derivation of that rule
;;;   in :OLD, and the insert phase every derivation in :NEW (as for a new
;;;   rule); DRed's re-derive keeps what still holds. EXPLAIN shows each
;;;   aggregate as one AGGREGATE-STEP; its witnesses are not premises, so a
;;;   "first free day" proof is one step deep, not one step per day.
;;;
;;; - FEATURES. :STRATIFIED-NEGATION :TIME-STEP :AGGREGATES :INCREMENTAL. Not :CHOICE,
;;;   :CONSTRAINT, :WEAK-CONSTRAINTS or :UNSTRATIFIED-NEGATION (those are
;;;   logic-backend-asp, L5; WEAK-INSTANCES still grounds weak rules here);
;;;   the protocol signals LOGIC-UNSUPPORTED-RULE / LOGIC-UNSTRATIFIABLE for
;;;   them, with USE-BACKEND.
;;;
;;; - DEFAULT. Loading this system sets LOGIC-PROTOCOL:*LOGIC-BACKEND* to a
;;;   DATALOG-BACKEND when it is NIL.
;;;
;;; - PORTABILITY. Portable CL only (SBCL, CCL, ECL): no implementation
;;;   internals (a write barrier on SBCL only, %PUBLISH); hash tables with
;;;   EQUAL keys; no reliance on hash-table iteration order for anything
;;;   the protocol returns.

(defclass datalog-backend (logic-backend) ()
  (:documentation "Semi-naive Datalog with DRed maintenance, stratified
negation and Dedalus time steps."))

(defun make-datalog-backend ()
  (make-instance 'datalog-backend))

(defmethod backend-name ((backend datalog-backend)) :datalog)

(defmethod backend-features ((backend datalog-backend))
  '(:stratified-negation :time-step :aggregates :incremental))

;;; ------------------------------------------------------------------
;;; The evaluator switch and the set-at-a-time thresholds (PERFORMANCE).
;;; Internal, not exported: tests/equivalence-test.lisp and
;;; tests/perf-test.lisp bind them.

(defvar *strategy* :auto
  "The evaluator the backend GFs run: :AUTO (the 0.2.0 evaluator, the
default) or :REFERENCE (the 0.1.0 evaluator, kept unchanged as the
equivalence oracle). Read on every backend GF call; one state works under
either.")

(defvar *set-at-a-time-ratio* 1/4
  "Under :AUTO, a maintenance phase runs set-at-a-time when, for some
relation R, its input delta D_R has |D_R| >= this * |R| (see the header).
NIL turns the ratio test off; 0 makes every non-empty phase set-at-a-time.")

(defvar *set-at-a-time-minimum* 256
  "Under :AUTO, a maintenance phase also runs set-at-a-time when some input
delta D_R has at least this many facts. NIL turns the absolute test off.")

(defvar *mode-hook* nil
  "NIL, or a function the :AUTO maintenance calls as (STRATUM PHASE MODE) once
for every stratum phase whose input delta is not empty: PHASE :OVER-DELETE or
:INSERT, MODE :PER-FACT or :SET-AT-A-TIME. For tests.")

(defun %auto-p ()
  "Is the :AUTO evaluator selected? A *STRATEGY* other than :AUTO or
:REFERENCE signals a TYPE-ERROR (with STORE-VALUE)."
  (check-type *strategy* (member :auto :reference))
  (eq *strategy* :auto))

;;; ------------------------------------------------------------------
;;; State
;;;
;;; Invariants:
;;; I1  the model (the RTABs) is the stratified fixpoint of BASE under the
;;;     :NORMAL rules;
;;; I2  a fact is in an RTAB's ALL table iff it is in the bucket of its
;;;     value at each position whose value table is built (P6);
;;; I3  every write to the RTABs or BASE goes through the four logged
;;;     mutators, and BACKEND-ADD-RULES replaces (never mutates) the rule
;;;     slots, so a rollback replays the undo log and restores the slots.
;;;     P7 is the exception: it writes new RTABs only and %FRESH-UPDATE
;;;     puts the old ones back.

(defmacro %publish (place value)
  "(SETF PLACE VALUE) for a cache other threads may read (README, Threads):
VALUE is fully built before it becomes visible. A write barrier on SBCL
(weakly ordered CPUs); elsewhere a plain SETF."
  `(progn
     #+sbcl (sb-thread:barrier (:write))
     (setf ,place ,value)))

(defconstant +small-table-size+ 4
  "The initial :SIZE of every table made per delta, round or level (P6).")

(defconstant +bucket-list-limit+ 16
  "An index bucket is a list of facts up to this many, then an EQUAL hash
table (P6).")

(defstruct (rtab (:constructor %make-rtab (all)))
  (all nil :type hash-table)            ; fact -> T
  (index #() :type simple-vector))      ; per argument position: NIL or an EQUAL table value -> bucket

(defun make-rtab (&optional size)
  "An empty RTAB; SIZE, when known, presizes its ALL table."
  (%make-rtab (if size
                  (make-hash-table :test 'equal :size (max size +small-table-size+))
                  (make-hash-table :test 'equal))))

(defun %make-small-rtab ()
  (make-rtab +small-table-size+))

;;; A bucket (the facts of an RTAB with one value at one position) is a
;;; list of facts while small, else an EQUAL hash table fact -> T. A
;;; missing bucket is NIL: no fact.

(declaim (inline %bucket-count))
(defun %bucket-count (bucket)
  (if (listp bucket) (length bucket) (hash-table-count bucket)))

(defmacro %do-facts ((var set) &body body)
  "Run BODY with VAR on each fact of SET: an RTAB's ALL table or a bucket."
  (let ((s (gensym "SET")) (fn (gensym "FN")) (v (gensym)))
    `(let ((,s ,set))
       (flet ((,fn (,var) ,@body))
         (declare (dynamic-extent #',fn))
         (if (listp ,s)
             (dolist (,var ,s) (,fn ,var))
             (maphash (lambda (,var ,v) (declare (ignore ,v)) (,fn ,var)) ,s))))))

(defun %bucket-add (table arg fact)
  "Add FACT to the bucket of ARG in TABLE (one position's value table)."
  (let ((bucket (gethash arg table)))
    (cond ((hash-table-p bucket) (setf (gethash fact bucket) t))
          ((nthcdr +bucket-list-limit+ bucket)
           (let ((h (make-hash-table :test 'equal :size (* 2 +bucket-list-limit+))))
             (dolist (f bucket) (setf (gethash f h) t))
             (setf (gethash fact h) t
                   (gethash arg table) h)))
          (t (setf (gethash arg table) (cons fact bucket))))))

(defun %build-position (tab pos)
  "TAB's value table for argument position POS, built from its ALL table and
published (P6: built on first use). Reads may build one at the same time
on a shared state: each builds its own complete table and the last one
stays, so any table a reader holds is right."
  (let* ((all (rtab-all tab))
         ;; A quarter of the facts: most positions have repeated values.
         (table (make-hash-table :test 'equal
                                 :size (max 16 (floor (hash-table-count all) 4)))))
    (%do-facts (f all)
      (let ((tail (nthcdr pos (cdr f))))
        (when (consp tail)
          (push f (gethash (car tail) table)))))
    (maphash (lambda (value bucket)
               (when (nthcdr +bucket-list-limit+ bucket)
                 (let ((h (make-hash-table :test 'equal :size (length bucket))))
                   (dolist (f bucket) (setf (gethash f h) t))
                   (setf (gethash value table) h))))
             table)
    (%publish (svref (rtab-index tab) pos) table)))

(defun %rtab-bucket (tab pos value)
  "The bucket of VALUE at position POS of TAB, or NIL (no such fact)."
  (let ((index (rtab-index tab)))
    (and (< pos (length index))
         (let ((table (or (svref index pos) (%build-position tab pos))))
           (values (gethash value table))))))

(defstruct (crule (:constructor %make-crule (rule kind head body)))
  rule kind head body
  (aggregated '())                      ; relations read inside its aggregates
  (compiled nil))                       ; :AUTO only: %CRULE-COMPILED fills it once

(defstruct (dstate (:constructor make-dstate ()))
  (rels (make-hash-table :test 'eq))       ; relation -> RTAB (the model)
  (base (make-hash-table :test 'equal))    ; fact -> T
  (rules '())                              ; CRULEs, PROGRAM-RULES order
  (normal '())
  (next '())
  (strata (vector '()))                    ; stratum -> :NORMAL CRULEs, rule order
  (stratum-of (make-hash-table :test 'eq)) ; relation -> stratum (absent: 0)
  (readers (make-hash-table :test 'eq))    ; relation -> ((CRULE INDEX STRATUM) ...) positive atoms
  (neg-readers (make-hash-table :test 'eq)) ; relation -> ((CRULE INDEX STRATUM) ...) (not ATOM)
  (agg-readers (make-hash-table :test 'eq)) ; relation -> CRULEs that read it inside an aggregate
  (sizes (make-hash-table :test 'eq))      ; head relation -> (N): its size last time P7 built it
  (log :off)                               ; undo log during a transaction
  (heights nil)                            ; EXPLAIN cache, dropped on every write
  (cone nil)                               ; :AUTO EXPLAIN cache (P5), (COVERED . HEIGHTS), dropped likewise
  (pending-base '())                       ; P7 overlay: base facts not yet in BASE (%BASE adds them)
  (parent-base nil)                        ; overlay (BACKEND-ASSUME): the parent's BASE, read only
  (shared nil))                            ; overlay: EQ set of relations whose RTAB is the parent's

(defun %stratum (st relation)
  (gethash relation (dstate-stratum-of st) 0))

(defun in-model-p (st fact)
  (let ((tab (gethash (car fact) (dstate-rels st))))
    (and tab (gethash fact (rtab-all tab)) t)))

(defun %base (st)
  "ST's BASE table. A P7 overlay keeps its assumed facts in PENDING-BASE
until the first call needs the table: a query never does. Overlays are read
by the one call that made them, so this write is not shared."
  (let ((pending (dstate-pending-base st)))
    (when pending
      (let* ((old (dstate-base st))
             (table (make-hash-table :test 'equal
                                     :size (+ (hash-table-count old) (length pending)))))
        (maphash (lambda (f v) (setf (gethash f table) v)) old)
        (dolist (f pending) (setf (gethash f table) t))
        (setf (dstate-base st) table
              (dstate-pending-base st) '())))
    (dstate-base st)))

(defun base-p (st fact)
  (and (or (gethash fact (%base st))
           (let ((parent (dstate-parent-base st)))
             (and parent (gethash fact parent))))
       t))

(defun %map-base (fn st)
  "Call FN on each base fact of ST (an overlay's parent's ones included)."
  (let ((parent (dstate-parent-base st)))
    (when parent
      (maphash (lambda (f v) (declare (ignore v)) (funcall fn f)) parent)))
  (maphash (lambda (f v) (declare (ignore v)) (funcall fn f)) (%base st)))

(defun %base-list (st)
  (let ((facts '()))
    (%map-base (lambda (f) (push f facts)) st)
    facts))

(defun %rtab-insert (tab fact)
  "Add FACT to TAB's ALL table and to its bucket at each position whose
value table is built; T. Nothing, and NIL, when it is there already."
  (let* ((all (rtab-all tab))
         (n (hash-table-count all)))
    (setf (gethash fact all) t)
    (when (> (hash-table-count all) n)
      (let ((index (rtab-index tab)))
        (loop for arg in (cdr fact)
              for pos of-type fixnum from 0
              do (when (>= pos (length index))
                   (let ((new (make-array (1+ pos) :initial-element nil)))
                     (replace new index)
                     (setf (rtab-index tab) new
                           index new)))
                 (let ((table (svref index pos)))
                   (when table
                     (%bucket-add table arg fact))))
        t))))

(defun %writable (st relation)
  "An overlay must never write a parent's RTAB (BACKEND-ASSUME copies every
relation a write can reach up front)."
  (let ((shared (dstate-shared st)))
    (when (and shared (gethash relation shared))
      (error "Datalog overlay: write to the shared relation ~S" relation))))

(defun %raw-model-add (st fact)
  (%writable st (car fact))
  (%rtab-insert (or (gethash (car fact) (dstate-rels st))
                    (setf (gethash (car fact) (dstate-rels st)) (make-rtab)))
                fact))

(defun %raw-model-remove (st fact)
  (%writable st (car fact))
  (let ((tab (gethash (car fact) (dstate-rels st))))
    (when (and tab (remhash fact (rtab-all tab)))
      (loop for arg in (cdr fact)
            for pos of-type fixnum from 0
            do (let ((table (svref (rtab-index tab) pos)))
                 (when table
                   (let ((bucket (gethash arg table)))
                     (if (hash-table-p bucket)
                         (progn (remhash fact bucket)
                                (when (zerop (hash-table-count bucket))
                                  (remhash arg table)))
                         (let ((rest (remove fact bucket :test #'equal :count 1)))
                           (if rest
                               (setf (gethash arg table) rest)
                               (remhash arg table)))))))))))

(defun %log (st op fact)
  (let ((log (dstate-log st)))
    (unless (eq log :off)
      (setf (dstate-log st) (cons (cons op fact) log))))
  (setf (dstate-heights st) nil
        (dstate-cone st) nil))

(defun model-add (st fact)
  "Add FACT to the model; T when it was not there."
  (unless (in-model-p st fact)
    (%raw-model-add st fact)
    (%log st :model-add fact)
    t))

(defun model-remove (st fact)
  "Remove FACT from the model; T when it was there."
  (when (in-model-p st fact)
    (%raw-model-remove st fact)
    (%log st :model-remove fact)
    t))

(defun base-add (st fact)
  (unless (base-p st fact)
    (setf (gethash fact (%base st)) t)
    (%log st :base-add fact)
    t))

(defun base-remove (st fact)
  (when (base-p st fact)
    (remhash fact (%base st))
    (%log st :base-remove fact)
    t))

(defun %undo (st entry)
  (let ((fact (cdr entry)))
    (ecase (car entry)
      (:model-add (%raw-model-remove st fact))
      (:model-remove (%raw-model-add st fact))
      (:base-add (remhash fact (%base st)))
      (:base-remove (setf (gethash fact (%base st)) t)))))

(defun %rule-slots (st)
  (list (dstate-rules st) (dstate-normal st) (dstate-next st) (dstate-strata st)
        (dstate-stratum-of st) (dstate-readers st) (dstate-neg-readers st)
        (dstate-agg-readers st) (dstate-sizes st)))

(defun %restore-rule-slots (st slots)
  (destructuring-bind (rules normal next strata stratum-of readers neg-readers agg-readers sizes) slots
    (setf (dstate-rules st) rules (dstate-normal st) normal (dstate-next st) next
          (dstate-strata st) strata (dstate-stratum-of st) stratum-of
          (dstate-readers st) readers (dstate-neg-readers st) neg-readers
          (dstate-agg-readers st) agg-readers (dstate-sizes st) sizes)))

(defmacro with-transaction ((st) &body body)
  "Run BODY; on a non-local exit undo every write it made to ST."
  (let ((s (gensym "STATE")) (saved (gensym "SLOTS")) (ok (gensym "OK")))
    `(let* ((,s ,st)
            (,saved (%rule-slots ,s))
            (,ok nil))
       (setf (dstate-log ,s) '())
       (unwind-protect
            (multiple-value-prog1 (progn ,@body) (setf ,ok t))
         (unless ,ok
           (dolist (entry (dstate-log ,s)) ; newest first
             (%undo ,s entry))
           (%restore-rule-slots ,s ,saved))
         (setf (dstate-log ,s) :off
               (dstate-heights ,s) nil
               (dstate-cone ,s) nil)))))

(defun %not-p (lit)
  (and (consp lit) (symbolp (car lit)) (string= (symbol-name (car lit)) "NOT")))

(defun %aggregated-relations (body)
  "The relations read inside the aggregates of BODY, each once."
  (let ((out '()))
    (dolist (lit body (nreverse out))
      (when (aggregate-literal-p lit)
        (dolist (inner (aggregate-body lit))
          (let ((atom (cond ((logic-atom-p inner) inner)
                            ((and (%not-p inner) (logic-atom-p (second inner))) (second inner)))))
            (when atom (pushnew (car atom) out))))))))

(defun %install-rules (st rules)
  "Append RULES to ST with fresh rule slots (strata, readers). Returns the
new CRULEs."
  (let* ((new (mapcar (lambda (r)
                        (let ((cr (%make-crule r (rule-kind r) (rule-head r) (rule-body r))))
                          (setf (crule-aggregated cr) (%aggregated-relations (rule-body r)))
                          cr))
                      rules))
         (all (append (dstate-rules st) new))
         (normal (remove :normal all :key #'crule-kind :test-not #'eq))
         (next (remove :next all :key #'crule-kind :test-not #'eq))
         (strata (stratify (mapcar #'crule-rule normal)))
         (stratum-of (make-hash-table :test 'eq))
         (readers (make-hash-table :test 'eq))
         (neg-readers (make-hash-table :test 'eq))
         (agg-readers (make-hash-table :test 'eq))
         (sizes (make-hash-table :test 'eq)))
    ;; Size hints (P7): one cell per head relation, kept across ADD-RULES.
    ;; The table never changes after this; the cells are written without a
    ;; lock (a fixnum; any value is a valid hint).
    (dolist (cr normal)
      (let ((r (car (crule-head cr))))
        (unless (gethash r sizes)
          (setf (gethash r sizes) (or (gethash r (dstate-sizes st)) (list 0))))))
    (dolist (cr normal)
      (dolist (r (crule-aggregated cr))
        (push cr (gethash r agg-readers))))
    (loop for relations in strata
          for s from 0
          do (dolist (r relations) (setf (gethash r stratum-of) s)))
    (let ((vector (make-array (max 1 (length strata)) :initial-element '())))
      (dolist (cr (reverse normal))
        (let ((s (gethash (car (crule-head cr)) stratum-of 0)))
          (push cr (aref vector s))
          (loop for lit in (reverse (crule-body cr))
                for i downfrom (1- (length (crule-body cr)))
                do (cond ((logic-atom-p lit)
                          (push (list cr i s) (gethash (car lit) readers)))
                         ((and (%not-p lit) (logic-atom-p (second lit)))
                          (push (list cr i s) (gethash (car (second lit)) neg-readers)))))))
      (setf (dstate-rules st) all (dstate-normal st) normal (dstate-next st) next
            (dstate-strata st) vector (dstate-stratum-of st) stratum-of
            (dstate-readers st) readers (dstate-neg-readers st) neg-readers
            (dstate-agg-readers st) agg-readers (dstate-sizes st) sizes))
    ;; Compiled now, not on first use: reads must not write shared state.
    (dolist (cr new) (%crule-compiled cr))
    new))

;;; ------------------------------------------------------------------
;;; Joins
;;;
;;; A VIEW says which facts a positive atom sees:
;;;   :NEW     the model as it is now;
;;;   :OLD     the model before this maintenance call, for strata already
;;;            maintained: (model - net added) + net removed (*CHANGE*);
;;;   integer  facts whose least height (*HEIGHTS*) is at most that.
;;; A negated atom reads :OLD under :OLD and the model otherwise.

(defvar *change* nil
  "During maintenance: relation -> (fact -> :ADDED | :REMOVED), the net
model change of the current call.")

(defvar *heights* nil
  "During EXPLAIN: fact -> least proof height.")

(defun %change-status (fact)
  (let ((table (and *change* (gethash (car fact) *change*))))
    (and table (gethash fact table))))

(defun %changed (relation status)
  "The facts of RELATION with net STATUS in *CHANGE*."
  (let ((table (and *change* (gethash relation *change*))))
    (when table
      (loop for f being the hash-keys of table using (hash-value s)
            when (eq s status) collect f))))

(defun %note (fact status)
  "Record a net change of FACT; a fact that comes back cancels out."
  (let ((table (or (gethash (car fact) *change*)
                   (setf (gethash (car fact) *change*) (make-hash-table :test 'equal)))))
    (if (gethash fact table)
        (remhash fact table)
        (setf (gethash fact table) status))))

(defun %visible-p (st fact view)
  (cond ((eq view :new) (in-model-p st fact))
        ((eq view :old) (case (%change-status fact)
                          (:removed t)
                          (:added nil)
                          (t (in-model-p st fact))))
        (t (let ((h (gethash fact *heights*))) (and h (<= h view))))))

(defun %val (x env)
  (if (logic-variable-p x)
      (let ((b (assoc x env))) (if b (cdr b) x))
      x))

(defun %bound-p (x env)
  (not (logic-variable-p (%val x env))))

(defun %unify-args (pattern args env)
  "ENV extended so that the terms PATTERN match the constants ARGS, or :FAIL."
  (loop
    (cond ((and (null pattern) (null args)) (return env))
          ((or (null pattern) (null args)) (return :fail)))
    (let ((v (%val (pop pattern) env))
          (a (pop args)))
      (cond ((logic-variable-p v) (push (cons v a) env))
            ((not (equal v a)) (return :fail))))))

;;; Candidate rows (#24). A join whose last filter always fails derives
;;; nothing, so the per-derivation charges never come; every fact a join
;;; looks at is counted too, one step per +ROWS-PER-STEP+, so the step limit
;;; and the deadline (tested in CHARGE-BUDGET) stop it.

(defconstant +rows-per-step+ 64)

(defvar *row-meter* nil "The BUDGET-METER of the operation running now, or NIL.")

(defvar *rows* 0 "Candidate rows looked at since the last charge.")
(declaim (fixnum *rows*))

(declaim (inline %count-row))
(defun %count-row ()
  (when (and *row-meter* (>= (incf *rows*) +rows-per-step+))
    (setf *rows* 0)
    (charge-budget *row-meter*)))

(defmacro %with-row-meter ((meter) &body body)
  `(let ((*row-meter* ,meter) (*rows* 0))
     ,@body))

(defun %candidates (st atom env view)
  "A fresh list of facts of ATOM's relation that VIEW sees and that may match
ATOM under ENV (the caller unifies)."
  (let* ((args (mapcar (lambda (x) (%val x env)) (cdr atom)))
         (tab (gethash (car atom) (dstate-rels st))))
    (if (notany #'logic-variable-p args)
        (let ((fact (cons (car atom) args)))
          (and (%visible-p st fact view) (list fact)))
        (let ((source (and tab (rtab-all tab))))
          (when tab
            (loop for a in args
                  for pos from 0
                  unless (logic-variable-p a)
                    do (let ((bucket (%rtab-bucket tab pos a)))
                         (cond ((null bucket) (setf source nil) (return))
                               ((< (%bucket-count bucket) (%bucket-count source))
                                (setf source bucket))))))
          (let ((out '()))
            (when source
              (%do-facts (f source)
                (when (or (eq view :new) (%visible-p st f view))
                  (push f out))))
            (when (eq view :old)
              (setf out (nconc (%changed (car atom) :removed) out)))
            out)))))

(defun %builtin-holds (name a b)
  (flet ((compare (int-fn str-fn)
           (cond ((and (rationalp a) (rationalp b)) (and (funcall int-fn a b) t))
                 ((and (stringp a) (stringp b)) (and (funcall str-fn a b) t))
                 (t nil))))
    (cond ((string= name "=") (equal a b))
          ((string= name "/=") (not (equal a b)))
          ((string= name "<") (compare #'< #'string<))
          ((string= name "<=") (compare #'<= #'string<=))
          ((string= name ">") (compare #'> #'string>))
          ((string= name ">=") (compare #'>= #'string>=))
          ((string= name "GLOB") (and (stringp a) (stringp b) (%glob a b)))
          ((string= name "PREFIX")
           (and (stringp a) (stringp b) (<= (length a) (length b))
                (string= a b :end2 (length a))))
          (t (error "Unknown built-in ~S" name)))))

(defun %glob (pattern string)
  "Does PATTERN (* any run, ? one character) match the whole of STRING?
Greedy, backtracking to the last * only (#23): at most |PATTERN| x |STRING|
steps, linear for the usual patterns, and no recursion."
  (declare (string pattern string))
  (let ((np (length pattern)) (ns (length string))
        (i 0) (j 0) (star -1) (mark 0))
    (declare (fixnum np ns i j star mark))
    (loop
      (cond ((< j ns)
             (let ((c (and (< i np) (char pattern i))))
               (cond ((and c (char/= c #\*) (or (char= c #\?) (char= c (char string j))))
                      (incf i) (incf j))
                     ((eql c #\*)
                      ;; remember the star; first let it match nothing
                      (setf star i mark j)
                      (incf i))
                     ((>= star 0)
                      ;; let the last star take one more character
                      (setf i (1+ star)
                            mark (1+ mark)
                            j mark))
                     (t (return nil)))))
            (t
             (loop while (and (< i np) (char= (char pattern i) #\*)) do (incf i))
             (return (= i np)))))))

(defun %ground-in-p (lit env)
  (every (lambda (x) (%bound-p x env)) (cdr lit)))

(defun %filter-holds-p (st lit env view)
  "LIT (a built-in or a negation, every variable bound) under ENV."
  (if (%not-p lit)
      (let ((inner (second lit)))
        (if (builtin-literal-p inner)
            (not (%builtin-holds (symbol-name (car inner))
                                 (%val (second inner) env) (%val (third inner) env)))
            (not (%visible-p st (cons (car inner) (mapcar (lambda (x) (%val x env)) (cdr inner)))
                             (if (eq view :old) :old :new)))))
      (%builtin-holds (symbol-name (car lit)) (%val (second lit) env) (%val (third lit) env))))

(defun %aggregate-inner-variables (lit)
  "The variables of the aggregate LIT's TERM and LITs, RESULT left out."
  (remove (aggregate-result lit)
          (atom-variables (cons (aggregate-term lit) (aggregate-body lit)))))

(defun %aggregate-ready-p (lit lits env)
  "Is the aggregate LIT (one of LITS, the literals left) ready under ENV:
every variable of its TERM and LITs that another literal of LITS has is
bound? The unbound rest occur only here: its locals."
  (let ((others (atom-variables (remove lit lits :count 1 :test #'eq))))
    (every (lambda (v) (or (%bound-p v env) (not (member v others))))
           (%aggregate-inner-variables lit))))

(defun %aggregate-solutions (st lit env view)
  "The solutions of the aggregate LIT under ENV (its group bound), its LITs
read in :OLD under VIEW :OLD and in the model otherwise: a list of (VALUE .
ENV), one per distinct binding of the locals."
  (let* ((locals (remove-if (lambda (v) (%bound-p v env)) (%aggregate-inner-variables lit)))
         (term (aggregate-term lit))
         (seen (make-hash-table :test 'equal :size +small-table-size+))
         (out '()))
    (%solve st (aggregate-body lit) env (if (eq view :old) :old :new)
            (lambda (e)
              (let ((key (mapcar (lambda (v) (%val v e)) locals)))
                (unless (gethash key seen)
                  (setf (gethash key seen) t)
                  (push (cons (%val term e) e) out)))))
    out))

(defun %fold (op values)
  "(values VALUE FOUND): OP (:MIN :MAX :SUM :COUNT) over VALUES, one per
solution. :MIN and :MAX of nothing are not found; :SUM skips non-rationals."
  (ecase op
    (:count (values (length values) t))
    (:sum (let ((sum 0))
            (dolist (v values (values sum t))
              (when (rationalp v) (incf sum v)))))
    ((:min :max)
     (if (null values)
         (values nil nil)
         (let ((best (first values)))
           (dolist (v (rest values) (values best t))
             (when (if (eq op :min) (term< v best) (term< best v))
               (setf best v))))))))

(defun %pick (lits env)
  "The literal to evaluate next and how: :FILTER, :BIND, :AGGREGATE or :ATOM."
  (let ((bind nil) (best nil) (best-score -1))
    (dolist (lit lits)
      (cond ((aggregate-literal-p lit)
             (when (%aggregate-ready-p lit lits env)
               (return-from %pick (values lit :aggregate))))
            ((%not-p lit)
             (when (%ground-in-p (second lit) env) (return-from %pick (values lit :filter))))
            ((builtin-literal-p lit)
             (let ((a (%bound-p (second lit) env)) (b (%bound-p (third lit) env)))
               (cond ((and a b) (return-from %pick (values lit :filter)))
                     ((and (or a b) (string= (symbol-name (car lit)) "=") (null bind))
                      (setf bind lit)))))
            (t (let ((score (count-if (lambda (x) (%bound-p x env)) (cdr lit))))
                 (when (> score best-score) (setf best lit best-score score))))))
    (cond (bind (values bind :bind))
          (best (values best :atom))
          (t (error "No literal of ~S can be evaluated under ~S (unsafe body)" lits env)))))

(defun %solve (st lits env view fn)
  "Call FN with every extension of ENV that satisfies all of LITS in VIEW."
  (if (null lits)
      (funcall fn env)
      (multiple-value-bind (lit how) (%pick lits env)
        (let ((rest (remove lit lits :count 1 :test #'eq)))
          (ecase how
            (:filter (when (%filter-holds-p st lit env view)
                       (%solve st rest env view fn)))
            (:bind (let ((a (second lit)) (b (third lit)))
                     (if (%bound-p a env)
                         (%solve st rest (acons (%val b env) (%val a env) env) view fn)
                         (%solve st rest (acons (%val a env) (%val b env) env) view fn))))
            (:aggregate
             (multiple-value-bind (value found)
                 (%fold (aggregate-operator lit)
                        (mapcar #'car (%aggregate-solutions st lit env view)))
               (when found
                 (let ((r (%val (aggregate-result lit) env)))
                   (cond ((logic-variable-p r) (%solve st rest (acons r value env) view fn))
                         ((equal r value) (%solve st rest env view fn)))))))
            (:atom (dolist (f (%candidates st lit env view))
                     (%count-row)
                     (let ((e (%unify-args (cdr lit) (cdr f) env)))
                       (unless (eq e :fail)
                         (%solve st rest e view fn))))))))))

(defun %without (list index)
  (loop for x in list for i from 0 unless (= i index) collect x))

(defun %solve-from (st crule index fact view fn)
  "Solutions of CRULE's body with literal INDEX bound to FACT. A positive
literal is consumed; for (not ATOM), ATOM is unified with FACT and the
negation stays in the body, so it is still checked in VIEW."
  (let* ((body (crule-body crule))
         (lit (nth index body)))
    (if (%not-p lit)
        (let ((env (%unify-args (cdr (second lit)) (cdr fact) '())))
          (unless (eq env :fail) (%solve st body env view fn)))
        (let ((env (%unify-args (cdr lit) (cdr fact) '())))
          (unless (eq env :fail) (%solve st (%without body index) env view fn))))))

(defun %head (crule env)
  (substitute-bindings (crule-head crule) env))

(defun %unify-head (crule fact)
  "The bindings that make CRULE's head FACT, or :FAIL."
  (if (eq (car (crule-head crule)) (car fact))
      (%unify-args (cdr (crule-head crule)) (cdr fact) '())
      :fail))

;;; ------------------------------------------------------------------
;;; Maintenance: one stratum at a time, lowest first. Per stratum S:
;;;
;;; 1. Over-delete (view :OLD): seeds are the retracted base facts of S, the
;;;    derivations of S's old rules through a net-removed lower fact (positive
;;;    literal) or a net-added lower fact (negated literal); then
;;;    transitively through S's own relations. A fact enters OD when it is in
;;;    the model and not a base fact. The removals are applied after OD is
;;;    complete, so S's relations still show the old model meanwhile.
;;; 2. Re-derive (view :NEW): each OD fact with a one-step derivation from
;;;    what remains comes back.
;;; 3. Insert (view :NEW, semi-naive worklist): the re-derived facts, the
;;;    asserted base facts of S, derivations through a net-added lower fact
;;;    (positive) or a net-removed one (negated), and the new rules' full
;;;    body solutions; then transitively through S's own relations.
;;;
;;; Charges: one per derivation (each body match, new head or not), one per
;;; over-deleted fact, one per re-derived fact, one per asserted base fact
;;; that enters the model, and one per 64 candidate rows a join looks at
;;; (%COUNT-ROW, #24).
;;;
;;; This is %MAINTAIN-STRATUM, the :REFERENCE path. Under :AUTO the same
;;; phases run in %MAINTAIN-STRATUM-AUTO, phases 1 and 3 per fact or
;;; set-at-a-time (PERFORMANCE, P3).

(defun %maintain (st retracted asserted new-crules meter)
  "Bring the model up to date after the base change RETRACTED / ASSERTED
(already applied to BASE) and the addition of NEW-CRULES. Returns the DELTA."
  (let ((*change* (make-hash-table :test 'eq))
        (n (length (dstate-strata st)))
        (maintain-stratum (if (%auto-p) #'%maintain-stratum-auto #'%maintain-stratum)))
    (dotimes (s n)
      (flet ((here (facts) (remove-if-not (lambda (f) (= (%stratum st (car f)) s)) facts)))
        (funcall maintain-stratum st s (here retracted) (here asserted)
                 (remove-if-not (lambda (cr) (member cr (aref (dstate-strata st) s)))
                                new-crules)
                 meter)))
    (let ((added '()) (removed '()))
      (maphash (lambda (rel table)
                 (declare (ignore rel))
                 (maphash (lambda (f status)
                            (if (eq status :added) (push f added) (push f removed)))
                          table))
               *change*)
      (make-delta :added added :removed removed))))

(defun %maintain-stratum (st s retracted asserted new meter)
  (let* ((rules (aref (dstate-strata st) s))
         (old-rules (remove-if (lambda (cr) (member cr new)) rules))
         (od (make-hash-table :test 'equal))
         (work '()))
    (flet ((lower-p (relation) (< (%stratum st relation) s))
           (readers (fact table rule-filter)
             (loop for entry in (gethash (car fact) table)
                   when (and (= (third entry) s) (funcall rule-filter (first entry)))
                     collect entry)))
      ;; 1. Over-delete.
      (flet ((od-add (f)
               (when (and (in-model-p st f) (not (base-p st f)) (not (gethash f od)))
                 (charge-budget meter)
                 (setf (gethash f od) t)
                 (push f work))))
        (dolist (f retracted) (od-add f))
        (dolist (cr old-rules)
          (loop for lit in (crule-body cr)
                for i from 0
                do (cond ((and (logic-atom-p lit) (lower-p (car lit)))
                          (dolist (g (%changed (car lit) :removed))
                            (%solve-from st cr i g :old
                                         (lambda (env) (charge-budget meter) (od-add (%head cr env))))))
                         ((and (%not-p lit) (logic-atom-p (second lit)))
                          (dolist (g (%changed (car (second lit)) :added))
                            (%solve-from st cr i g :old
                                         (lambda (env) (charge-budget meter) (od-add (%head cr env))))))))
          (when (%aggregate-dirty-p cr)
            (%solve st (crule-body cr) '() :old
                    (lambda (env) (charge-budget meter) (od-add (%head cr env))))))
        (loop while work
              do (let ((f (pop work)))
                   (dolist (entry (readers f (dstate-readers st)
                                           (lambda (cr) (not (member cr new)))))
                     (let ((cr (first entry)))
                       (%solve-from st cr (second entry) f :old
                                    (lambda (env) (charge-budget meter) (od-add (%head cr env)))))))))
      (let ((deleted (loop for f being the hash-keys of od collect f)))
        (dolist (f deleted)
          (model-remove st f)
          (%note f :removed))
        ;; 2. Re-derive.
        (dolist (f deleted)
          (when (%derivable-p st rules f)
            (charge-budget meter)
            (model-add st f)
            (%note f :added)
            (push f work))))
      ;; 3. Insert.
      (flet ((derive (cr)
               (lambda (env)
                 (charge-budget meter)
                 (let ((f (%head cr env)))
                   (when (model-add st f)
                     (%note f :added)
                     (push f work))))))
        (dolist (f asserted)
          (unless (in-model-p st f)
            (charge-budget meter)
            (model-add st f)
            (%note f :added)
            (push f work)))
        (dolist (cr old-rules)
          (loop for lit in (crule-body cr)
                for i from 0
                do (cond ((and (logic-atom-p lit) (lower-p (car lit)))
                          (dolist (g (%changed (car lit) :added))
                            (%solve-from st cr i g :new (derive cr))))
                         ((and (%not-p lit) (logic-atom-p (second lit)))
                          (dolist (g (%changed (car (second lit)) :removed))
                            (%solve-from st cr i g :new (derive cr))))))
          (when (%aggregate-dirty-p cr)
            (%solve st (crule-body cr) '() :new (derive cr))))
        (dolist (cr new)
          (%solve st (crule-body cr) '() :new (derive cr)))
        (loop while work
              do (let ((f (pop work)))
                   (dolist (entry (readers f (dstate-readers st) (constantly t)))
                     (let ((cr (first entry)))
                       (%solve-from st cr (second entry) f :new (derive cr))))))))))

(defun %aggregate-dirty-p (cr)
  "Does a relation CR reads inside an aggregate have a net change in this
call (*CHANGE*)?"
  (some (lambda (relation)
          (let ((table (gethash relation *change*)))
            (and table (plusp (hash-table-count table)))))
        (crule-aggregated cr)))

(defun %derivable-p (st rules fact)
  "Does one of RULES derive FACT in one step from the current model?"
  (dolist (cr rules nil)
    (let ((env (%unify-head cr fact)))
      (unless (eq env :fail)
        (%solve st (crule-body cr) env :new
                (lambda (e) (declare (ignore e)) (return-from %derivable-p t)))))))

;;; ------------------------------------------------------------------
;;; Protocol GFs

(defmethod backend-make-state ((backend datalog-backend))
  (make-dstate))

(defmethod backend-add-rules :around ((backend datalog-backend) state rules meter)
  (declare (ignore state rules))
  (%with-row-meter (meter) (call-next-method)))

(defmethod backend-add-rules ((backend datalog-backend) state rules meter)
  (with-transaction (state)
    (let ((new (%install-rules state rules)))
      (%maintain state '() '() (remove :normal new :key #'crule-kind :test-not #'eq) meter))))

(defmethod backend-update :around ((backend datalog-backend) state assert retract meter)
  (declare (ignore state assert retract))
  (%with-row-meter (meter) (call-next-method)))

(defmethod backend-update ((backend datalog-backend) state assert retract meter)
  (let* ((in-assert (let ((h (make-hash-table :test 'equal :size (max +small-table-size+ (length assert)))))
                      (dolist (f assert h) (setf (gethash f h) t))))
         (retracted (remove-if-not (lambda (f) (and (base-p state f) (not (gethash f in-assert))))
                                   retract))
         (asserted (remove-if (lambda (f) (base-p state f)) assert))
         (reach (and (null retracted) asserted (%auto-p)
                     (%reach state (%relations asserted)))))
    (if (and reach (%fresh-load-p state asserted reach))
        (%fresh-update state asserted reach meter)
        (with-transaction (state)
          (dolist (f retracted) (base-remove state f))
          (dolist (f asserted) (base-add state f))
          (%maintain state retracted asserted '() meter)))))

(defmethod backend-tick :around ((backend datalog-backend) state meter)
  (declare (ignore state))
  (%with-row-meter (meter) (call-next-method)))

(defmethod backend-tick ((backend datalog-backend) state meter)
  (with-transaction (state)
    (let ((next (if (%auto-p)
                    (%next-base-auto state meter)
                    (let ((next (make-hash-table :test 'equal)))
                      (dolist (cr (dstate-next state) next)
                        (%solve state (crule-body cr) '() :new
                                (lambda (env)
                                  (charge-budget meter)
                                  (setf (gethash (%head cr env) next) t))))))))
      (let ((retracted (remove-if (lambda (f) (gethash f next)) (%base-list state)))
            (asserted (loop for f being the hash-keys of next
                            unless (base-p state f) collect f)))
        (dolist (f retracted) (base-remove state f))
        (dolist (f asserted) (base-add state f))
        (%maintain state retracted asserted '() meter)))))

(defmethod backend-query :around ((backend datalog-backend) state pattern meter)
  (declare (ignore state pattern))
  (%with-row-meter (meter) (call-next-method)))

(defmethod backend-query ((backend datalog-backend) state pattern meter)
  (if (%auto-p)
      (%query-auto state pattern meter)
      (let ((answers '())
            (variables (rule-variables pattern)))
        (setf (budget-meter-partial-function meter) (lambda () answers))
        (%solve state pattern '() :new
                (lambda (env)
                  (push (mapcar (lambda (v) (cons v (cdr (assoc v env)))) variables) answers)
                  (charge-budget meter)))
        answers)))

(defmethod backend-facts ((backend datalog-backend) state relation)
  (flet ((facts-of (tab) (loop for f being the hash-keys of (rtab-all tab) collect f)))
    (if relation
        (let ((tab (gethash relation (dstate-rels state))))
          (and tab (facts-of tab)))
        (loop for tab being the hash-values of (dstate-rels state)
              nconc (facts-of tab)))))

(defmethod backend-base-facts ((backend datalog-backend) state)
  (%base-list state))

;;; ------------------------------------------------------------------
;;; :ASSUME (logic-protocol 0.3, BACKEND-ASSUME). An overlay is a DSTATE that
;;; shares the parent's rule slots (never mutated, I3), reads the parent's
;;; BASE through PARENT-BASE and keeps its own BASE for the assumed facts,
;;; and has its own RELS table: the RTAB of every relation a write can reach
;;; (the assumed facts' relations and, transitively, the heads of the rules
;;; that read them, positively or under NOT) is a private copy; every other
;;; RTAB is the parent's, listed in SHARED, and %WRITABLE refuses a write to
;;; it. The overlay is then maintained by the ordinary BACKEND-UPDATE. The
;;; parent is only read, so many threads may assume on one state at once.

(defun %copy-rtab (tab)
  (let ((copy (make-rtab (hash-table-count (rtab-all tab)))))
    (%do-facts (f (rtab-all tab)) (%rtab-insert copy f))
    copy))

(defun %reach (st relations)
  "RELATIONS (a list) and every relation whose rules read one of them,
transitively: an EQ set."
  (let ((seen (make-hash-table :test 'eq :size +small-table-size+))
        (work (copy-list relations)))
    (loop while work
          do (let ((r (pop work)))
               (unless (gethash r seen)
                 (setf (gethash r seen) t)
                 (dolist (table (list (dstate-readers st) (dstate-neg-readers st)))
                   (dolist (entry (gethash r table))
                     (push (car (crule-head (first entry))) work)))
                 (dolist (cr (gethash r (dstate-agg-readers st)))
                   (when (crule-head cr)
                     (push (car (crule-head cr)) work))))))
    seen))

(defun %relations (facts)
  "The relations of FACTS, each once."
  (let ((out '()))
    (dolist (f facts out)
      (unless (member (car f) out :test #'eq)
        (push (car f) out)))))

(defun %overlay (st facts &optional (reach (%reach st (%relations facts))) fresh)
  "An overlay over ST ready to take FACTS as base facts: the RTABs of REACH
copied, or, when FRESH, left out (P7 installs new ones)."
  (let ((overlay (make-dstate))
        (shared (make-hash-table :test 'eq)))
    (setf (dstate-base overlay) (make-hash-table :test 'equal
                                                 :size (if fresh
                                                           +small-table-size+
                                                           (max +small-table-size+ (length facts))))
          (dstate-parent-base overlay) (dstate-base st)
          (dstate-rels overlay) (make-hash-table :test 'eq)
          (dstate-shared overlay) shared)
    (%restore-rule-slots overlay (%rule-slots st))
    (maphash (lambda (relation tab)
               (cond ((not (gethash relation reach))
                      (setf (gethash relation (dstate-rels overlay)) tab
                            (gethash relation shared) t))
                     ((not fresh)
                      (setf (gethash relation (dstate-rels overlay)) (%copy-rtab tab)))))
             (dstate-rels st))
    overlay))

(defmethod backend-assume :around ((backend datalog-backend) state rules facts meter)
  (declare (ignore state rules facts))
  (%with-row-meter (meter) (call-next-method)))

(defmethod backend-assume ((backend datalog-backend) state rules facts meter)
  (declare (ignore rules))
  (when (dstate-parent-base state)
    (error "Datalog: BACKEND-ASSUME on an overlay"))
  (let ((new (remove-if (lambda (f) (base-p state f)) facts)))
    (if (null new)
        state
        (let ((reach (%reach state (%relations new))))
          (if (%fresh-load-p state new reach)
              ;; P7: nothing to undo, the overlay is dropped on an exit.
              (let ((overlay (%overlay state new reach t))
                    (parent (dstate-rels state)))
                (%fresh-load overlay new reach (lambda (r) (gethash r parent)) meter)
                overlay)
              (let ((overlay (%overlay state new reach)))
                (backend-update backend overlay new '() meter)
                overlay))))))

(defmethod backend-copy-state ((backend datalog-backend) state rules)
  "logic-protocol 0.8 COPY-PROGRAM: a new state sharing STATE's rule slots
and compiled rules (never mutated, I3; plans are shared by threads anyway,
E2) with copies of its RTABs and BASE. Reads STATE only."
  (declare (ignore rules))
  (when (dstate-parent-base state)
    (error "Datalog: BACKEND-COPY-STATE on an overlay"))
  (let ((copy (make-dstate))
        (base (dstate-base state)))
    (%restore-rule-slots copy (%rule-slots state))
    (setf (dstate-base copy) (make-hash-table :test 'equal
                                              :size (max +small-table-size+ (hash-table-count base))))
    (maphash (lambda (f v) (setf (gethash f (dstate-base copy)) v)) base)
    (maphash (lambda (relation tab)
               (setf (gethash relation (dstate-rels copy)) (%copy-rtab tab)))
             (dstate-rels state))
    copy))

;;; ------------------------------------------------------------------
;;; Explain (unbudgeted). Least heights, level by level: base facts 0; a
;;; fact gets height K when some rule derives it with every positive premise
;;; of height <= K-1 (negations read the model).

(defun %compute-heights (st)
  (let ((heights (make-hash-table :test 'equal)))
    (%map-base (lambda (f) (setf (gethash f heights) 0)) st)
    (let ((*heights* heights))
      (loop for k from 1
            do (let ((fresh '()))
                 (dolist (cr (dstate-normal st))
                   (%solve st (crule-body cr) '() (1- k)
                           (lambda (env)
                             (let ((f (%head cr env)))
                               (unless (gethash f heights) (push f fresh))))))
                 (when (null fresh) (return))
                 (dolist (f fresh) (setf (gethash f heights) k)))))
    heights))

(defun %heights (st)
  (or (dstate-heights st)
      (%publish (dstate-heights st) (%compute-heights st))))

(defun %facts< (a b)
  "Lexicographic FACT< on two lists of facts of the same length."
  (loop for x in a for y in b
        do (cond ((fact< x y) (return t))
                 ((fact< y x) (return nil)))
        finally (return nil)))

(defun %positive-premises (crule env)
  (loop for lit in (crule-body crule)
        when (logic-atom-p lit) collect (substitute-bindings lit env)))

(defun %prove (st fact memo)
  (or (gethash fact memo)
      (setf (gethash fact memo)
            (if (base-p st fact)
                (make-instance 'proof :fact fact)
                (let ((limit (1- (gethash fact *heights*))))
                  (dolist (cr (dstate-normal st)
                              (error "No proof of ~S in the model" fact))
                    (let ((env0 (%unify-head cr fact))
                          (found nil) (best nil) (best-premises nil))
                      (unless (eq env0 :fail)
                        (%solve st (crule-body cr) env0 limit
                                (lambda (env)
                                  (let ((premises (%positive-premises cr env)))
                                    (when (or (not found) (%facts< premises best-premises))
                                      (setf found t best env best-premises premises)))))
                        (when found
                          (return (%make-proof st cr fact best best-premises memo)))))))))))

(defun %make-proof (st cr fact env premises memo)
  (let ((body (crule-body cr)))
    (make-instance 'proof
                   :fact fact
                   :rule (crule-rule cr)
                   :premises (mapcar (lambda (p) (%prove st p memo)) premises)
                   :negated (loop for lit in body
                                  when (and (%not-p lit) (logic-atom-p (second lit)))
                                    collect (substitute-bindings (second lit) env))
                   :builtins (loop for lit in body
                                   when (or (builtin-literal-p lit)
                                            (and (%not-p lit) (builtin-literal-p (second lit))))
                                     collect (substitute-bindings lit env))
                   :bindings (mapcar (lambda (v) (cons v (cdr (assoc v env))))
                                     (rule-variables (crule-rule cr)))
                   :aggregates (loop for lit in body
                                     when (aggregate-literal-p lit)
                                       collect (%aggregate-step st lit env)))))

(defun %lists< (a b)
  "Lexicographic FACT< on two lists of facts; a proper prefix is smaller."
  (loop
    (cond ((null b) (return nil))
          ((null a) (return t))
          ((fact< (car a) (car b)) (return t))
          ((fact< (car b) (car a)) (return nil))
          (t (pop a) (pop b)))))

(defun %aggregate-step (st lit env)
  "The AGGREGATE-STEP of the aggregate LIT in a proof step with bindings ENV
(logic-protocol model.lisp): value, count, and the sorted, bounded
witnesses (for :MIN / :MAX only the solutions at the value)."
  (let* ((solutions (%aggregate-solutions st lit env :new))
         (op (aggregate-operator lit))
         (value (%fold op (mapcar #'car solutions)))
         (positive (remove-if-not #'logic-atom-p (aggregate-body lit)))
         (witnesses '()))
    (dolist (s solutions)
      (when (or (member op '(:count :sum)) (equal (car s) value))
        (push (mapcar (lambda (a) (substitute-bindings a (cdr s))) positive) witnesses)))
    (setf witnesses (sort (remove-duplicates witnesses :test #'equal) #'%lists<))
    (make-instance 'aggregate-step
                   :literal (substitute-bindings lit env)
                   :value value
                   :count (length solutions)
                   :witnesses (subseq witnesses 0 (min +aggregate-witness-limit+
                                                       (length witnesses))))))

(defun %prefix-bound (prefix body)
  "Variables the positive atoms, the = chain and the aggregates of PREFIX
bind (an aggregate binds its result once its group, in BODY, is bound)."
  (let ((bound (atom-variables (remove-if-not #'logic-atom-p prefix)))
        (equalities (remove-if-not (lambda (l) (and (builtin-literal-p l)
                                                    (string= (symbol-name (car l)) "=")))
                                   prefix))
        (aggregates (loop for l in prefix
                          when (aggregate-literal-p l)
                            collect (cons (aggregate-result l)
                                          (aggregate-group-variables l body)))))
    (flet ((known-p (x) (or (logic-constant-p x) (member x bound))))
      (loop
        (let ((changed nil))
          (dolist (a aggregates)
            (when (and (logic-variable-p (car a)) (not (member (car a) bound))
                       (every #'known-p (cdr a)))
              (push (car a) bound) (setf changed t)))
          (dolist (e equalities)
            (let ((a (second e)) (b (third e)))
              (cond ((and (logic-variable-p b) (not (member b bound)) (known-p a))
                     (push b bound) (setf changed t))
                    ((and (logic-variable-p a) (not (member a bound)) (known-p b))
                     (push a bound) (setf changed t)))))
          (unless changed (return bound)))))))

(defun %has-solution-p (st lits)
  (%solve st lits '() :new (lambda (env) (declare (ignore env)) (return-from %has-solution-p t)))
  nil)

(defun %why-not (st fact)
  (let ((reasons '()))
    (dolist (cr (dstate-normal st))
      (let ((env (%unify-head cr fact)))
        (unless (eq env :fail)
          (let ((b (mapcar (lambda (lit) (substitute-bindings lit env)) (crule-body cr))))
            (loop for k from 0 below (length b)
                  do (let* ((prefix (subseq b 0 (1+ k)))
                            (bound (%prefix-bound prefix b))
                            (kept (remove-if-not
                                   (lambda (lit)
                                     (or (logic-atom-p lit)
                                         (every (lambda (v) (member v bound))
                                                (if (aggregate-literal-p lit)
                                                    (remove-if-not
                                                     #'logic-variable-p
                                                     (cons (aggregate-result lit)
                                                           (aggregate-group-variables lit b)))
                                                    (atom-variables lit)))))
                                   prefix)))
                       (unless (%has-solution-p st kept)
                         (push (make-instance 'why-not-reason :rule (crule-rule cr)
                                                              :literal (nth k b) :index k)
                               reasons)
                         (return))))))))
    (make-instance 'why-not :fact fact :reasons (nreverse reasons))))

(defmethod backend-explain ((backend datalog-backend) state fact)
  (if (in-model-p state fact)
      (let ((*heights* (if (%auto-p) (%heights-auto state fact) (%heights state))))
        (%prove state fact (make-hash-table :test 'equal)))
      (%why-not state fact)))

;;; ------------------------------------------------------------------
;;; The 0.2.0 evaluator (:AUTO, PERFORMANCE P1-P5). The four entry points the
;;; GFs call under :AUTO are %MAINTAIN-STRATUM-AUTO, %QUERY-AUTO,
;;; %NEXT-BASE-AUTO and %HEIGHTS-AUTO. They read the shared state and write
;;; it only through the logged mutators and %NOTE (I3), so transactions and
;;; deltas work exactly as under :REFERENCE, and %PROVE / %WHY-NOT are
;;; shared. The :REFERENCE evaluator above stays as it is; P6 changes only
;;; the shared model index (%RTAB-INSERT).
;;;
;;; Two rules keep the executor simple and every iteration legal:
;;; E1  No model write while a plan runs. A callback charges and records its
;;;     result in a local table or list (OD, PENDING, the heads of one seed,
;;;     answers, the next base facts, heights); the model writes, each with
;;;     its %NOTE, happen between plan runs. So scans walk the model's own
;;;     tables in place (CLHS 18.1.2.2), and CONTINUE from CHARGE-BUDGET
;;;     resumes in a consistent state.
;;; E2  Plans are data. Static plans depend only on their rule and are kept
;;;     on the CRULE; sized plans live for one call. Nothing kept refers to
;;;     the model, the strata or the readers, so a rollback or a new
;;;     stratification leaves them valid.

(defvar *old-removed* nil
  "During one stratum's maintenance under :AUTO: relation -> RTAB of its net
removals in this call, or :NONE (P4). Filled on the first :OLD read of the
relation. Only lower relations are asked for (they are the only ones with a
*CHANGE* table while the stratum's over-delete runs), and a lower relation's
net change is final, so an entry never goes stale.")

(defun %old-removed-rtab (relation)
  "RELATION's net removals in this call, indexed like a relation (P4), or NIL."
  (let ((changes (and *change* (gethash relation *change*))))
    (when changes
      (let ((cached (and *old-removed* (gethash relation *old-removed*))))
        (cond ((eq cached :none) nil)
              (cached cached)
              (t (let ((removed (loop for f being the hash-keys of changes using (hash-value s)
                                      when (eq s :removed) collect f)))
                   (let ((tab (and removed (%rtab-of removed))))
                     (when *old-removed*
                       (setf (gethash relation *old-removed*) (or tab :none)))
                     tab))))))))

(defun %rtab-of (facts)
  "A fresh small RTAB holding FACTS (P6)."
  (let ((tab (%make-small-rtab)))
    (dolist (f facts tab)
      (%rtab-insert tab f))))

(defun %tab-count (tab)
  (if tab (hash-table-count (rtab-all tab)) 0))

(defun %delta-rtab (st relation facts)
  "FACTS, distinct facts of RELATION that are all in the model, indexed like
a relation: the model's own RTAB when they are the whole relation (a bulk
load, a level of pure base facts), else a fresh small one. Used only while
no write happens (E1)."
  (let ((model (gethash relation (dstate-rels st))))
    (if (and model (= (length facts) (hash-table-count (rtab-all model))))
        model
        (%rtab-of facts))))

;;; P1. Compiled literals and rules.

(defstruct (clit (:constructor %make-clit (kind index relation vars consts)))
  "A literal compiled against its rule's variable numbering."
  (kind :atom :type symbol)           ; :ATOM, :NOT (negated atom), :TEST (built-in), :NOT-TEST,
                                      ;   :AGGREGATE (RELATION holds the CAGG, VARS the group)
  (index -1 :type fixnum)             ; position in the body as written; -1 for a head
  (relation nil)                      ; atoms: the relation; built-ins: the operator's SYMBOL-NAME
  (vars #() :type simple-vector)      ; per argument: the variable number, or NIL for a constant
  (consts #() :type simple-vector))   ; per argument: the constant where VARS holds NIL

(defstruct (cagg (:constructor %make-cagg))
  "An aggregate literal compiled against its rule's numbering. The inner
environment extends the rule's: the same numbers for the rule's variables,
then the locals."
  (op :count :type symbol)
  (result nil)                        ; the result's variable number, or NIL
  (result-const nil)                  ; the constant result when RESULT is NIL
  (term nil)                          ; the term's inner variable number, or NIL
  (term-const nil)                    ; the constant term when TERM is NIL
  (nvars 0 :type fixnum)              ; the inner environment's length
  (locals #() :type simple-vector)    ; the locals' inner variable numbers
  (plan #() :type simple-vector))     ; static plan of the LITs, the group bound

(defstruct (comp (:constructor %make-comp (nvars head body atoms positive)))
  "A rule compiled once (P1), with its static seed plans."
  (nvars 0 :type fixnum)              ; the length of an environment
  (head nil)                          ; the head CLIT
  (body #() :type simple-vector)      ; CLITs, written order
  (atoms #() :type simple-vector)     ; per body index: for (not ATOM), ATOM as an :ATOM CLIT
  (positive nil)                      ; does the body have a positive atom?
  (seeds #() :type simple-vector)     ; per body index: a static seeded plan, or NIL (built-ins)
  (rederive #() :type simple-vector)) ; static seeded plan: step 0 matches the head

(defstruct (pstep (:constructor %make-pstep))
  "One step of a plan (P2). Every argument action is fixed when the plan is
made: there is no undo, and no slot is tested for NIL at run time."
  (op :scan :type symbol)             ; :SEED :SCAN :PROBE :TEST :BIND :AGGREGATE
  (clit nil)
  (codes #() :type simple-vector)     ; :SEED / :SCAN, per argument: 0 check the constant,
                                      ;   1 check the bound variable, 2 bind the variable
  (keys #() :type simple-vector)      ; :SCAN: positions known on entry, variables first
  (source :view)                      ; atoms: :VIEW, (:DELTA . RTAB), (:MINUS . RTAB), (:HEIGHT H . N)
  (target 0 :type fixnum)             ; :BIND, :AGGREGATE: the variable it sets (-1: compare)
  (from 0 :type fixnum)               ; :BIND: the argument (0 or 1) it takes the value of
  (scratch nil))                      ; :PROBE and (not ATOM): a fact-shaped list. A template
                                      ;   only: static plans are shared by threads, so
                                      ;   %RUN-PLAN fills a copy per run (logic-backend-datalog#11)

(declaim (inline %arg %match))

(defun %arg (c i env)
  "The value of argument I of C under ENV."
  (let ((v (svref (clit-vars c) i)))
    (if v (svref env v) (svref (clit-consts c) i))))

(defun %match (fact codes vars consts env)
  "Does FACT fit the argument CODES (and have their arity)? Binds the slots
coded 2."
  (declare (simple-vector codes vars consts env))
  (let ((args (cdr fact)))
    (dotimes (i (length codes) (null args))
      (when (atom args) (return nil))
      (let ((a (car args)))
        (setf args (cdr args))
        (case (svref codes i)
          (0 (unless (equal a (svref consts i)) (return nil)))
          (1 (unless (equal a (svref env (svref vars i))) (return nil)))
          (t (setf (svref env (svref vars i)) a)))))))

(defun %instantiate (c env)
  "A fresh fact: the atom C with ENV's values."
  (declare (simple-vector env))
  (let* ((vars (clit-vars c))
         (consts (clit-consts c))
         (args '()))
    (declare (simple-vector vars consts))
    (loop for i of-type fixnum from (1- (length vars)) downto 0
          do (push (let ((v (svref vars i))) (if v (svref env v) (svref consts i))) args))
    (cons (clit-relation c) args)))

(defun %fill (step fact env)
  "FACT, this run's copy of STEP's scratch, holding C's values under ENV: a
lookup key only."
  (let* ((c (pstep-clit step))
         (vars (clit-vars c))
         (consts (clit-consts c)))
    (loop for cell on (cdr fact)
          for i of-type fixnum from 0
          do (setf (car cell) (let ((v (svref vars i))) (if v (svref env v) (svref consts i)))))
    fact))

(defun %env (nvars)
  (make-array nvars :initial-element nil))

(defun %numbering (variables)
  "An EQ table: variable -> its position in VARIABLES."
  (let ((table (make-hash-table :test 'eq :size +small-table-size+)))
    (loop for v in variables
          for i from 0
          do (setf (gethash v table) i))
    table))

(defun %compile-literal (lit index numbering)
  "LIT (a head atom, or the body literal at INDEX) as a CLIT. A variable
NUMBERING lacks gets the next number."
  (flet ((make (kind relation args)
           (let* ((n (length args))
                  (vars (make-array n :initial-element nil))
                  (consts (make-array n :initial-element nil)))
             (loop for a in args
                   for i from 0
                   do (if (logic-variable-p a)
                          (setf (svref vars i)
                                (or (gethash a numbering)
                                    (setf (gethash a numbering) (hash-table-count numbering))))
                          (setf (svref consts i) a)))
             (%make-clit kind index relation vars consts))))
    (cond ((aggregate-literal-p lit) (%compile-aggregate lit index numbering))
          ((%not-p lit)
           (let ((inner (second lit)))
             (if (builtin-literal-p inner)
                 (make :not-test (symbol-name (car inner)) (cdr inner))
                 (make :not (car inner) (cdr inner)))))
          ((builtin-literal-p lit) (make :test (symbol-name (car lit)) (cdr lit)))
          (t (make :atom (car lit) (cdr lit))))))

(defun %compile-aggregate (lit index numbering)
  "The aggregate LIT at INDEX as an :AGGREGATE CLIT. NUMBERING holds every
rule variable (RULE-VARIABLES), so the group is the LIT's variables it
has; the locals are numbered after them in a copy."
  (let* ((inner (let ((copy (make-hash-table :test 'eq :size (hash-table-count numbering))))
                  (maphash (lambda (k v) (setf (gethash k copy) v)) numbering)
                  copy))
         (vars (%aggregate-inner-variables lit))
         (group (remove-if-not (lambda (v) (gethash v numbering)) vars))
         (locals (remove-if (lambda (v) (gethash v numbering)) vars))
         (body (%compile-body (aggregate-body lit) inner))
         (result (aggregate-result lit))
         (term (aggregate-term lit))
         (nvars (hash-table-count inner))
         (group-numbers (mapcar (lambda (v) (gethash v numbering)) group))
         (agg (%make-cagg
               :op (aggregate-operator lit)
               :result (and (logic-variable-p result) (gethash result numbering))
               :result-const (and (not (logic-variable-p result)) result)
               :term (and (logic-variable-p term) (gethash term inner))
               :term-const (and (not (logic-variable-p term)) term)
               :nvars nvars
               :locals (map 'simple-vector (lambda (v) (gethash v inner)) locals)
               :plan (%plan nil nvars (coerce body 'list) group-numbers (constantly :view)))))
    (%make-clit :aggregate index agg
                (coerce group-numbers 'simple-vector)
                (make-array (length group-numbers) :initial-element nil))))

(defun %aggregate-value (st agg env view)
  "(values VALUE FOUND): the compiled aggregate AGG under ENV, its LITs read
in :OLD under VIEW :OLD and in the model otherwise."
  (let ((inner (make-array (cagg-nvars agg) :initial-element nil))
        (locals (cagg-locals agg))
        (term (cagg-term agg))
        (op (cagg-op agg)))
    (replace inner env)
    (when (member op '(:min :max))
      ;; A repeated solution changes no minimum or maximum: no table of the
      ;; solutions seen, no list of values (%FOLD's order, TERM<).
      (let ((best nil) (found nil))
        (%run-plan st (cagg-plan agg) 0 inner (if (eq view :old) :old :new)
                   (lambda (e)
                     (let ((v (if term (svref e term) (cagg-term-const agg))))
                       (when (or (not found)
                                 (if (eq op :min) (term< v best) (term< best v)))
                         (setf best v found t)))))
        (return-from %aggregate-value (values best found))))
    (%aggregate-fold st agg inner locals term view)))

(defun %aggregate-fold (st agg inner locals term view)
  "%AGGREGATE-VALUE for :COUNT and :SUM: the distinct solutions folded."
  (let ((seen (make-hash-table :test 'equal :size +small-table-size+))
        (values '()))
    (block solve
      (%run-plan st (cagg-plan agg) 0 inner (if (eq view :old) :old :new)
                 (lambda (e)
                   (let ((key (map 'list (lambda (v) (svref e v)) locals)))
                     (unless (gethash key seen)
                       (setf (gethash key seen) t)
                       (push (if term (svref e term) (cagg-term-const agg)) values)
                       ;; No locals: one solution at most.
                       (when (zerop (length locals))
                         (return-from solve)))))))
    (%fold (cagg-op agg) values)))

(defun %compile-body (literals numbering)
  (let ((i -1))
    (map 'simple-vector (lambda (lit) (%compile-literal lit (incf i) numbering)) literals)))

(defun %as-atom (c)
  "The atom inside the negated-atom CLIT C, as an :ATOM CLIT at C's index."
  (%make-clit :atom (clit-index c) (clit-relation c) (clit-vars c) (clit-consts c)))

(defun %compile-crule (crule)
  "CRULE compiled once (P1): its variables numbered in the order of
(RULE-VARIABLES RULE), aggregate locals left out, so an environment is a SIMPLE-VECTOR
indexed by variable number and the proof bindings come out in order; each
literal's arguments as constants or variable numbers; a static plan (%PLAN
with no state) per body literal that can seed a derivation, for the rest of
the body with that literal's variables bound, and one with the head's
variables bound (re-derive). Reads the rule only (E2)."
  (let* ((numbering (%numbering (rule-variables (crule-rule crule))))
         (head (%compile-literal (crule-head crule) -1 numbering))
         (body (%compile-body (crule-body crule) numbering))
         (comp (%make-comp (hash-table-count numbering) head body
                           (map 'simple-vector
                                (lambda (c) (and (eq (clit-kind c) :not) (%as-atom c)))
                                body)
                           (and (find :atom body :key #'clit-kind) t)))
         (nvars (comp-nvars comp))
         (literals (coerce body 'list)))
    (setf (comp-seeds comp)
          (map 'simple-vector
               (lambda (c)
                 (case (clit-kind c)
                   (:atom (%seeded-plan nvars c (remove c literals :test #'eq)))
                   ;; (not ATOM): ATOM is matched, the negation stays in the
                   ;; body and is checked in the view (as %SOLVE-FROM).
                   (:not (%seeded-plan nvars (svref (comp-atoms comp) (clit-index c)) literals))
                   (t nil)))
               body)
          (comp-rederive comp) (%seeded-plan nvars head literals))
    comp))

(defun %crule-compiled (crule)
  "CRULE's compiled form, kept on the CRULE. %INSTALL-RULES makes it, so
reads never write it."
  (or (crule-compiled crule)
      (%publish (crule-compiled crule) (%compile-crule crule))))

;;; P2. Plans.

(declaim (inline %known-arg-p))
(defun %known-arg-p (c i bound)
  (let ((v (svref (clit-vars c) i)))
    (or (null v) (= 1 (sbit bound v)))))

(defun %all-known-p (c bound)
  (dotimes (i (length (clit-vars c)) t)
    (unless (%known-arg-p c i bound) (return nil))))

(defun %ready-p (c bound)
  "Can the plan take C now: a negation or built-in with every variable bound,
or = with one side known?"
  (ecase (clit-kind c)
    (:atom nil)
    (:test (let ((a (%known-arg-p c 0 bound))
                 (b (%known-arg-p c 1 bound)))
             (or (and a b) (and (or a b) (string= (clit-relation c) "=")))))
    ((:not :not-test :aggregate) (%all-known-p c bound))))

(defun %atom-rank (c bound)
  "(values GROUP KNOWN) of the atom C: GROUP 0 when every argument is known
(a ground lookup), 1 when it shares a bound variable, else 2; KNOWN is the
number of known positions."
  (let ((vars (clit-vars c)) (known 0) (shares nil))
    (dotimes (i (length vars))
      (let ((v (svref vars i)))
        (cond ((null v) (incf known))
              ((= 1 (sbit bound v)) (incf known) (setf shares t)))))
    (values (cond ((= known (length vars)) 0) (shares 1) (t 2)) known)))

(defun %next-atom (literals bound sizes)
  "The atom of LITERALS to read next: the least group (%ATOM-RANK), then the
smallest source (SIZES, an alist, for a sized plan; the most known
positions for a static one), then written order."
  (let ((best nil) (best-group 0) (best-measure 0))
    (dolist (c literals best)
      (when (eq (clit-kind c) :atom)
        (multiple-value-bind (group known) (%atom-rank c bound)
          (let ((measure (if sizes (cdr (assoc c sizes :test #'eq)) (- known))))
            (when (or (null best)
                      (< group best-group)
                      (and (= group best-group)
                           (or (< measure best-measure)
                               (and (= measure best-measure)
                                    (< (clit-index c) (clit-index best))))))
              (setf best c best-group group best-measure measure))))))))

(defun %atom-step (c bound source &optional seed)
  "The step that reads the atom C, marking its variables in BOUND: per
argument check the constant, check the bound variable, or bind it (a
repeated variable binds once, then checks). SEED: a :SEED step, matched
against a given fact. Otherwise :PROBE when every argument is known, else
:SCAN with the positions known on entry as bucket keys."
  (let* ((vars (clit-vars c))
         (n (length vars))
         (codes (make-array n :initial-element 0))
         (var-keys '())
         (const-keys '())
         (fresh '()))
    (dotimes (i n)
      (let ((v (svref vars i)))
        (cond ((null v) (push i const-keys))
              ((= 1 (sbit bound v))
               (setf (svref codes i) 1)
               (unless (member v fresh) (push i var-keys)))
              (t (setf (svref codes i) 2
                       (sbit bound v) 1)
                 (push v fresh)))))
    (cond (seed (%make-pstep :op :seed :clit c :codes codes))
          ((null fresh)
           (%make-pstep :op :probe :clit c :source source
                        :scratch (cons (clit-relation c) (make-list n))))
          (t (%make-pstep :op :scan :clit c :codes codes :source source
                          :keys (coerce (append (nreverse var-keys) (nreverse const-keys))
                                        'simple-vector))))))

(defun %filter-step (c bound)
  "The step for C, ready per %READY-P: = with one side unknown binds it;
anything else is a test."
  (when (eq (clit-kind c) :aggregate)
    (let ((r (cagg-result (clit-relation c))))
      (return-from %filter-step
        (if (and r (zerop (sbit bound r)))
            (progn (setf (sbit bound r) 1)
                   (%make-pstep :op :aggregate :clit c :target r))
            (%make-pstep :op :aggregate :clit c :target -1)))))
  (if (and (eq (clit-kind c) :test) (not (%all-known-p c bound)))
      (let ((to (if (%known-arg-p c 0 bound) 1 0)))
        (setf (sbit bound (svref (clit-vars c) to)) 1)
        (%make-pstep :op :bind :clit c :target (svref (clit-vars c) to) :from (- 1 to)))
      (%make-pstep :op :test :clit c
                   :scratch (and (eq (clit-kind c) :not)
                                 (cons (clit-relation c) (make-list (length (clit-vars c))))))))

(defun %tab-size (tab c)
  "An upper bound on the facts of TAB that can match the atom C: TAB's count,
or the smallest bucket of C's constant arguments; 0 when TAB is NIL or has
no fact with one of them."
  (if (null tab)
      0
      (let ((n (hash-table-count (rtab-all tab)))
            (vars (clit-vars c))
            (consts (clit-consts c)))
        (dotimes (i (length vars) n)
          (unless (svref vars i)
            (let ((b (%rtab-bucket tab i (svref consts i))))
              (if b
                  (setf n (min n (%bucket-count b)))
                  (return 0))))))))

(defun %source-size (st c source view)
  "An upper bound on what the atom C reads from SOURCE in VIEW; 0 only when
it reads nothing, so a plan with a 0 can be dropped."
  (let* ((model (gethash (clit-relation c) (dstate-rels st)))
         (removed (and (eq view :old) (%old-removed-rtab (clit-relation c)))))
    (flet ((view-size () (+ (%tab-size model c) (%tab-size removed c))))
      (if (eq source :view)
          (view-size)
          (ecase (car source)
            (:delta (%tab-size (cdr source) c))
            ;; The delta is part of the view, so the count difference bounds
            ;; the rest (exactly under :NEW). Never subtract from a bucket.
            (:minus (max 0 (min (view-size)
                                (- (+ (%tab-count model) (%tab-count removed))
                                   (%tab-count (cdr source))))))
            (:height (if (minusp (cadr source))
                         0
                         (min (cddr source) (%tab-size model c)))))))))

(defun %plan (st nvars literals known sources &optional (view :new) bound)
  "A join plan (P2) for the compiled LITERALS with the variables KNOWN (or
the bit vector BOUND) bound: a SIMPLE-VECTOR of steps. SOURCES maps an atom
CLIT to what it reads: :VIEW (the model, or :OLD in VIEW :OLD), (:DELTA .
RTAB), (:MINUS . RTAB) (the view without the delta) or (:HEIGHT H . N)
(model facts of height <= H, N of them). Negations and built-ins come as
soon as their variables are bound, = as soon as one side is; then atoms by
group (ground, sharing a bound variable, the rest), then size, then written
order. With ST the sizes are those of now, and the result is NIL when some
atom reads nothing; with ST NIL the plan is static (bound positions, then
written order)."
  (let ((bound (or bound
                   (let ((b (make-array nvars :element-type 'bit :initial-element 0)))
                     (dolist (v known b) (setf (sbit b v) 1)))))
        (sizes '()))
    (when st
      (dolist (c literals)
        (when (eq (clit-kind c) :atom)
          (let ((n (%source-size st c (funcall sources c) view)))
            (when (zerop n) (return-from %plan nil))
            (push (cons c n) sizes)))))
    (let ((left (copy-list literals))
          (steps '()))
      (loop while left
            do (let ((c (find-if (lambda (c) (%ready-p c bound)) left)))
                 (if c
                     (push (%filter-step c bound) steps)
                     (progn
                       (setf c (%next-atom left bound sizes))
                       (unless c
                         (error "No literal of ~S can be evaluated (unsafe body)"
                                (mapcar #'clit-relation left)))
                       (push (%atom-step c bound (funcall sources c)) steps)))
                 (setf left (delete c left :test #'eq :count 1))))
      (coerce (nreverse steps) 'simple-vector))))

(defun %seeded-plan (nvars seed literals)
  "A static plan: step 0 matches a given fact against the atom SEED, then
LITERALS with SEED's variables bound."
  (let* ((bound (make-array nvars :element-type 'bit :initial-element 0))
         (first (%atom-step seed bound :view t)))
    (concatenate 'simple-vector
                 (vector first)
                 (%plan nil nvars literals '() (constantly :view) :new bound))))

;;; The executor.

(defun %bucket (tab step env)
  "The smallest candidate set of TAB for STEP under ENV: its ALL table when
no position is known, else the smallest bucket of the known positions, NIL
when one is missing. Stops at a bucket of one fact (P1)."
  (let ((keys (pstep-keys step)))
    (if (zerop (length keys))
        (rtab-all tab)
        (let* ((c (pstep-clit step))
               (vars (clit-vars c))
               (consts (clit-consts c))
               (best nil)
               (best-count 0))
          (dotimes (j (length keys) best)
            (let* ((p (svref keys j))
                   (v (svref vars p))
                   (b (%rtab-bucket tab p (if v (svref env v) (svref consts p)))))
              (if (null b)
                  (return nil)
                  (let ((n (%bucket-count b)))
                    (when (or (null best) (< n best-count))
                      (setf best b
                            best-count n)
                      (when (<= best-count 1) (return best)))))))))))

(defun %test-holds-p (st step scratch env view)
  "Does the filter STEP hold under ENV? A negated atom reads :OLD in VIEW
:OLD and the model otherwise (as %FILTER-HOLDS-P). SCRATCH is this run's
copy of STEP's scratch."
  (let ((c (pstep-clit step)))
    (ecase (clit-kind c)
      (:test (%builtin-holds (clit-relation c) (%arg c 0 env) (%arg c 1 env)))
      (:not-test (not (%builtin-holds (clit-relation c) (%arg c 0 env) (%arg c 1 env))))
      (:not (not (%visible-p st (%fill step scratch env) (if (eq view :old) :old :new)))))))

(defun %run-scratch (plan)
  "Fresh copies of PLAN's scratch keys for one run. Static plans live on the
CRULE and many threads run them at once (README, Threads), so the keys a run
writes must be its own (logic-backend-datalog#11)."
  (declare (simple-vector plan))
  (let ((scratch (make-array (length plan) :initial-element nil)))
    (dotimes (k (length plan) scratch)
      (let ((template (pstep-scratch (svref plan k))))
        (when template
          (setf (svref scratch k) (copy-list template)))))))

(defun %run-plan (st plan start env view fn)
  "Run PLAN's steps from START on ENV in VIEW (:NEW or :OLD), calling FN with
ENV for every solution. ENV is overwritten afterwards: FN copies what it
keeps, and writes no table a step may be reading (E1)."
  (declare (simple-vector plan env) (fixnum start) (function fn))
  (let ((n (length plan))
        (rels (dstate-rels st))
        (scratch (%run-scratch plan)))
    (declare (simple-vector scratch))
    (labels ((run (k)
               (declare (fixnum k))
               (if (= k n)
                   (funcall fn env)
                   (let ((step (svref plan k)))
                     (ecase (pstep-op step)
                       (:scan (scan step k))
                       (:probe (when (probe step k) (run (1+ k))))
                       (:test (when (%test-holds-p st step (svref scratch k) env view)
                                (run (1+ k))))
                       (:bind (setf (svref env (pstep-target step))
                                    (%arg (pstep-clit step) (pstep-from step) env))
                              (run (1+ k)))
                       (:aggregate
                        (let ((agg (clit-relation (pstep-clit step))))
                          (multiple-value-bind (value found) (%aggregate-value st agg env view)
                            (when found
                              (let ((target (pstep-target step)))
                                (cond ((>= target 0)
                                       (setf (svref env target) value)
                                       (run (1+ k)))
                                      ((equal value (if (cagg-result agg)
                                                        (svref env (cagg-result agg))
                                                        (cagg-result-const agg)))
                                       (run (1+ k)))))))))))))
             (walk (tab step k added exclude height)
               ;; The facts of TAB's best bucket that match STEP, skipping
               ;; those ADDED (a *CHANGE* table) or in EXCLUDE, and keeping
               ;; only those of height <= HEIGHT when it is given.
               (when tab
                 (let ((bucket (%bucket tab step env)))
                   (when bucket
                     (let* ((c (pstep-clit step))
                            (codes (pstep-codes step))
                            (vars (clit-vars c))
                            (consts (clit-consts c)))
                       (%do-facts (f bucket)
                         (%count-row)
                         (when (and (or (null added) (not (eq (gethash f added) :added)))
                                    (or (null exclude) (not (gethash f exclude)))
                                    (or (null height)
                                        (let ((h (gethash f *heights*)))
                                          (and h (<= h height))))
                                    (%match f codes vars consts env))
                           (run (1+ k)))))))))
             (walk-view (step k exclude)
               ;; :NEW is the model. :OLD is the model without the net
               ;; additions plus the net removals, read through their own
               ;; index (P4).
               (let ((rel (clit-relation (pstep-clit step))))
                 (if (eq view :old)
                     (let ((changes (and *change* (gethash rel *change*))))
                       (walk (gethash rel rels) step k changes exclude nil)
                       (when changes
                         (walk (%old-removed-rtab rel) step k nil exclude nil)))
                     (walk (gethash rel rels) step k nil exclude nil))))
             (scan (step k)
               (let ((source (pstep-source step)))
                 (if (eq source :view)
                     (walk-view step k nil)
                     (ecase (car source)
                       (:delta (walk (cdr source) step k nil nil nil))
                       (:minus (walk-view step k (rtab-all (cdr source))))
                       (:height (walk (gethash (clit-relation (pstep-clit step)) rels)
                                      step k nil nil (cadr source)))))))
             (probe (step k)
               (let ((fact (%fill step (svref scratch k) env))
                     (source (pstep-source step)))
                 (if (eq source :view)
                     (%visible-p st fact view)
                     (ecase (car source)
                       (:delta (gethash fact (rtab-all (cdr source))))
                       (:minus (and (%visible-p st fact view)
                                    (not (gethash fact (rtab-all (cdr source))))))
                       (:height (let ((h (gethash fact *heights*)))
                                  (and h (<= h (cadr source))))))))))
      (run start))))

(defun %run-seeded (st plan nvars fact view fn)
  "Run the static seeded PLAN with its step 0 matched against FACT."
  (let* ((seed (svref plan 0))
         (c (pstep-clit seed))
         (env (%env nvars)))
    (when (and (eq (clit-relation c) (car fact))
               (%match fact (pstep-codes seed) (clit-vars c) (clit-consts c) env))
      (%run-plan st plan 1 env view fn))))

(defun %solve-all (st comp view fn)
  "FN on every solution of COMP's whole body in VIEW, planned with the sizes
of now."
  (let ((plan (%plan st (comp-nvars comp) (coerce (comp-body comp) 'list) '()
                     (constantly :view) view)))
    (when plan
      (%run-plan st plan 0 (%env (comp-nvars comp)) view fn))))

(defun %join-deltas (st cr posd negd view fn)
  "FN on the solutions of CR's body (in VIEW) that read a delta (P3 rounds).
POSD and NEGD map a relation to a delta RTAB (or are NIL). For each positive
literal I whose relation has a POSD delta, a plan sized now where I reads
the delta; for each (not ATOM) at I whose relation has a NEGD delta, one
where ATOM reads it and the negation stays. In either, every earlier
positive literal (written order) whose relation has a POSD delta reads the
view without it, and the rest read the view. So a derivation is found at
the first literal, in written order, that reads a delta: once per round for
the positive deltas."
  (let* ((comp (%crule-compiled cr))
         (body (comp-body comp))
         (nvars (comp-nvars comp))
         (literals (coerce body 'list)))
    (dotimes (i (length body))
      (let* ((c (svref body i))
             (d (case (clit-kind c)
                  (:atom (and posd (gethash (clit-relation c) posd)))
                  (:not (and negd (gethash (clit-relation c) negd))))))
        (when d
          (let* ((seed (if (eq (clit-kind c) :atom) c (svref (comp-atoms comp) i)))
                 (plan (%plan st nvars (if (eq seed c) literals (cons seed literals)) '()
                              (lambda (x)
                                (let ((dx (and posd (gethash (clit-relation x) posd))))
                                  (cond ((eq x seed) (cons :delta d))
                                        ((and dx (< (clit-index x) i)) (cons :minus dx))
                                        (t :view))))
                              view)))
            (when plan
              (%run-plan st plan 0 (%env nvars) view fn))))))))

(defun %read-in-stratum-p (st relation s)
  "Does a rule of stratum S read RELATION through a positive atom?"
  (loop for entry in (gethash relation (dstate-readers st))
          thereis (= (third entry) s)))

(defun %round-deltas (st s facts)
  "FACTS (distinct, all in the model) as delta RTABs by relation (an EQ
table), for the relations a rule of stratum S reads positively."
  (let ((groups (make-hash-table :test 'eq :size +small-table-size+))
        (deltas (make-hash-table :test 'eq :size +small-table-size+)))
    (dolist (f facts)
      (push f (gethash (car f) groups)))
    (maphash (lambda (relation group)
               (when (%read-in-stratum-p st relation s)
                 (setf (gethash relation deltas) (%delta-rtab st relation group))))
             groups)
    deltas))

;;; P3. Phase inputs and modes.

(defun %set-at-a-time-p (st deltas)
  "Is a maintenance phase whose input delta is DELTAS, a list of
(RELATION . FACTS), run set-at-a-time (P3)? True when some FACTS has at
least *SET-AT-A-TIME-MINIMUM* elements, or at least *SET-AT-A-TIME-RATIO*
times the relation's size (its facts in the model of ST now, plus those of
FACTS not in it). A NIL threshold does not apply."
  (let ((ratio *set-at-a-time-ratio*)
        (minimum *set-at-a-time-minimum*))
    (loop for (relation . facts) in deltas
          for n = (length facts)
            thereis (and (plusp n)
                         (or (and minimum (>= n minimum))
                             (and ratio
                                  (>= n (* ratio
                                           (+ (%tab-count (gethash relation (dstate-rels st)))
                                              (count-if-not (lambda (f) (in-model-p st f))
                                                            facts))))))))))

(defun %phase-mode (st s phase &rest parts)
  "The mode of PHASE (:OVER-DELETE or :INSERT) of stratum S from its input
delta D, given as PARTS: lists of (RELATION . FACTS), the facts distinct and
the parts disjoint. NIL when D is empty (nothing to do, nothing reported);
otherwise :SET-AT-A-TIME or :PER-FACT (%SET-AT-A-TIME-P), after calling
*MODE-HOOK* with (S PHASE MODE)."
  (let ((d (make-hash-table :test 'eq :size +small-table-size+)))
    (dolist (part parts)
      (dolist (entry part)
        (when (cdr entry)
          (setf (gethash (car entry) d) (append (cdr entry) (gethash (car entry) d))))))
    (when (plusp (hash-table-count d))
      (let ((mode (if (%set-at-a-time-p st (loop for relation being the hash-keys of d
                                                   using (hash-value facts)
                                                 collect (cons relation facts)))
                      :set-at-a-time
                      :per-fact)))
        (when *mode-hook*
          (funcall *mode-hook* s phase mode))
        mode))))

(defun %lower-reads (st s rules)
  "(values POSITIVE NEGATED AGGREGATED): EQ sets of the lower relations
RULES (of stratum S) read through positive atoms, of the relations they read
under NOT, and of those they read inside aggregates."
  (let ((positive (make-hash-table :test 'eq :size +small-table-size+))
        (negated (make-hash-table :test 'eq :size +small-table-size+))
        (aggregated (make-hash-table :test 'eq :size +small-table-size+)))
    (dolist (cr rules)
      (dolist (r (crule-aggregated cr))
        (setf (gethash r aggregated) t))
      (loop for c across (comp-body (%crule-compiled cr))
            do (case (clit-kind c)
                 (:atom (when (< (%stratum st (clit-relation c)) s)
                          (setf (gethash (clit-relation c) positive) t)))
                 (:not (setf (gethash (clit-relation c) negated) t)))))
    (values positive negated aggregated)))

(defun %lower-changes (relations status)
  "((RELATION . FACTS) ...): the facts of each of RELATIONS (an EQ set) with
net STATUS in this call, for those that have some."
  (loop for relation being the hash-keys of relations
        for facts = (%changed relation status)
        when facts collect (cons relation facts)))

(defun %by-relation (facts)
  "FACTS without duplicates, as ((RELATION . FACTS) ...)."
  (let ((seen (make-hash-table :test 'equal :size +small-table-size+))
        (groups (make-hash-table :test 'eq :size +small-table-size+)))
    (dolist (f facts)
      (unless (gethash f seen)
        (setf (gethash f seen) t)
        (push f (gethash (car f) groups))))
    (loop for relation being the hash-keys of groups using (hash-value group)
          collect (cons relation group))))

;;; Maintenance under :AUTO.

(defun %derivable-auto-p (st rules fact)
  "Does one of RULES derive FACT in one step from the current model?
(%DERIVABLE-P on compiled rules: the head matched, then the static
re-derive plan.)"
  (dolist (cr rules nil)
    (when (eq (car (crule-head cr)) (car fact))
      (let ((comp (%crule-compiled cr)))
        (%run-seeded st (comp-rederive comp) (comp-nvars comp) fact :new
                     (lambda (env)
                       (declare (ignore env))
                       (return-from %derivable-auto-p t)))))))

(defun %first-derivations (st new meter)
  "The distinct heads, not in the model, of the solutions of the NEW rules'
bodies in the model as it is now, one charge per solution. The model is not
written (E1)."
  (let ((seen (make-hash-table :test 'equal :size +small-table-size+))
        (heads '()))
    (dolist (cr new (nreverse heads))
      (let* ((comp (%crule-compiled cr))
             (head (comp-head comp)))
        (%solve-all st comp :new
                    (lambda (env)
                      (charge-budget meter)
                      (let ((h (%instantiate head env)))
                        (unless (or (gethash h seen) (in-model-p st h))
                          (setf (gethash h seen) t)
                          (push h heads)))))))))

(defun %over-delete-auto (st s old new retracted pos neg od mode meter &optional dirty)
  "Phase 1 of %MAINTAIN-STRATUM-AUTO in MODE: OD (fact -> T) gets every fact
with a derivation by an OLD rule of stratum S in :OLD through a fact already
in OD, a RETRACTED fact, a POS fact (lower net removals, (RELATION . FACTS))
at a positive literal or a NEG fact (lower net additions) at a negated one.
A fact enters OD when it is in the model and not a base fact, with one
charge, plus one per derivation, as in %MAINTAIN-STRATUM. OD is that
closure in either mode."
  (let ((work '()))
    (labels ((od-add (f)
               (when (and (in-model-p st f) (not (base-p st f)) (not (gethash f od)))
                 (charge-budget meter)
                 (setf (gethash f od) t)
                 (push f work)))
             (derive (cr)
               (let ((head (comp-head (%crule-compiled cr))))
                 (lambda (env)
                   (charge-budget meter)
                   (od-add (%instantiate head env))))))
      (dolist (f retracted)
        (od-add f))
      ;; Rules whose aggregates read a changed relation: every derivation
      ;; in :OLD (AGGREGATES in the header).
      (dolist (cr dirty)
        (%solve-all st (%crule-compiled cr) :old (derive cr)))
      (ecase mode
        (:per-fact
         ;; The 0.1.0 worklist on compiled rules: one seed per fact and literal.
         (dolist (cr old)
           (let ((comp (%crule-compiled cr))
                 (fn (derive cr)))
             (loop for c across (comp-body comp)
                   for i from 0
                   do (dolist (g (case (clit-kind c)
                                   (:atom (cdr (assoc (clit-relation c) pos)))
                                   (:not (cdr (assoc (clit-relation c) neg)))))
                        (%run-seeded st (svref (comp-seeds comp) i) (comp-nvars comp) g :old fn)))))
         (loop while work
               do (let ((f (pop work)))
                    (dolist (entry (gethash (car f) (dstate-readers st)))
                      (let ((cr (first entry)))
                        (when (and (= (third entry) s) (not (member cr new)))
                          (let ((comp (%crule-compiled cr)))
                            (%run-seeded st (svref (comp-seeds comp) (second entry))
                                         (comp-nvars comp) f :old (derive cr)))))))))
        (:set-at-a-time
         ;; Round 0 joins the lower changes; round K+1 the facts round K
         ;; added to OD (the retracted ones count for round 0). Nothing is
         ;; removed until OD is complete, so S's relations show the old
         ;; model throughout.
         (let ((posd (make-hash-table :test 'eq :size +small-table-size+))
               (negd (make-hash-table :test 'eq :size +small-table-size+)))
           (dolist (entry pos)
             (setf (gethash (car entry) posd) (%old-removed-rtab (car entry))))
           (dolist (entry neg)
             (setf (gethash (car entry) negd) (%delta-rtab st (car entry) (cdr entry))))
           (dolist (cr old)
             (%join-deltas st cr posd negd :old (derive cr))))
         (loop while work
               do (let ((deltas (%round-deltas st s work)))
                    (setf work '())
                    (when (plusp (hash-table-count deltas))
                      (dolist (cr old)
                        (%join-deltas st cr deltas nil :old (derive cr)))))))))))

(defun %insert-auto (st s old rules own first pos neg mode meter)
  "Phase 3 of %MAINTAIN-STRATUM-AUTO in MODE, from OWN (the facts of stratum
S that entered the model: asserted and re-derived), FIRST (the new rules'
first derivations, not in the model yet), POS (lower net additions read
positively) and NEG (lower net removals read under NOT), as
((RELATION . FACTS) ...). The OLD rules join OWN, POS and NEG; every rule
of S (RULES) joins what the phase adds. One charge per derivation."
  (ecase mode
    (:per-fact
     ;; The 0.1.0 worklist on compiled rules. A seed's heads enter the model
     ;; after its plan returns (E1).
     (let ((work (copy-list own)))
       (flet ((enter (heads)
                (dolist (h heads)
                  (when (model-add st h)
                    (%note h :added)
                    (push h work))))
              (seed (comp i fact)
                (let ((head (comp-head comp))
                      (heads '()))
                  (%run-seeded st (svref (comp-seeds comp) i) (comp-nvars comp) fact :new
                               (lambda (env)
                                 (charge-budget meter)
                                 (push (%instantiate head env) heads)))
                  heads)))
         (enter first)
         (dolist (cr old)
           (let ((comp (%crule-compiled cr)))
             (loop for c across (comp-body comp)
                   for i from 0
                   do (dolist (g (case (clit-kind c)
                                   (:atom (cdr (assoc (clit-relation c) pos)))
                                   (:not (cdr (assoc (clit-relation c) neg)))))
                        (enter (seed comp i g))))))
         (loop while work
               do (let ((f (pop work)))
                    (dolist (entry (gethash (car f) (dstate-readers st)))
                      (when (= (third entry) s)
                        (enter (seed (%crule-compiled (first entry)) (second entry) f)))))))))
    (:set-at-a-time
     ;; Round 0: the old rules join OWN, POS and NEG; FIRST is already
     ;; pending. Round R+1 joins, with every rule, what round R produced,
     ;; which enters the model when round R ends.
     (let ((pending (make-hash-table :test 'equal :size +small-table-size+))
           (heads '()))
       (flet ((collect (cr)
                (let ((head (comp-head (%crule-compiled cr))))
                  (lambda (env)
                    (charge-budget meter)
                    (let ((h (%instantiate head env)))
                      (unless (or (gethash h pending) (in-model-p st h))
                        (setf (gethash h pending) t)
                        (push h heads)))))))
         (dolist (h first)
           (setf (gethash h pending) t)
           (push h heads))
         (let ((posd (%round-deltas st s own))
               (negd (make-hash-table :test 'eq :size +small-table-size+)))
           (dolist (entry pos)
             (setf (gethash (car entry) posd) (%delta-rtab st (car entry) (cdr entry))))
           (dolist (entry neg)
             (setf (gethash (car entry) negd) (%old-removed-rtab (car entry))))
           (dolist (cr old)
             (%join-deltas st cr posd negd :new (collect cr))))
         (loop while heads
               do (let ((entered heads))
                    (setf heads '()
                          pending (make-hash-table :test 'equal :size +small-table-size+))
                    (dolist (h entered)
                      (when (model-add st h)
                        (%note h :added)))
                    (let ((deltas (%round-deltas st s entered)))
                      (when (plusp (hash-table-count deltas))
                        (dolist (cr rules)
                          (%join-deltas st cr deltas nil :new (collect cr))))))))))))

(defun %maintain-stratum-auto (st s retracted asserted new meter)
  "%MAINTAIN-STRATUM under :AUTO, with the same arguments, phases, charges
and result (the model and *CHANGE* updated through the logged mutators and
%NOTE): over-delete, re-derive, insert. Over-delete and insert each choose
PER-FACT or SET-AT-A-TIME from their input delta D (%SET-AT-A-TIME-P), tell
*MODE-HOOK* (S PHASE MODE) when D is not empty, and run on compiled rules
(P1, P2) with an indexed :OLD view (P4); re-derive is per fact.

D, per relation (the same in every regime, so the phases reported never
depend on the mode):
- over-delete: RETRACTED; the net removals of the lower relations the old
  rules of S read positively; the net additions of those they read under
  NOT (the joins the phase starts from; the new rules take no part);
- insert: ASSERTED as passed (one already in the model counts but is not
  joined), the re-derived facts, the new rules' first derivations (their
  distinct heads not in the model, from a full solve over the model after
  re-derive); the net additions of the lower relations the old rules read
  positively; the net removals of those they read under NOT."
  (let* ((rules (aref (dstate-strata st) s))
         (old (remove-if (lambda (cr) (member cr new)) rules))
         (*old-removed* (make-hash-table :test 'eq :size +small-table-size+))
         (od (make-hash-table :test 'equal :size +small-table-size+)))
    (multiple-value-bind (pos-reads neg-reads agg-reads) (%lower-reads st s old)
      ;; 1. Over-delete (view :OLD).
      (let* ((pos (%lower-changes pos-reads :removed))
             (neg (%lower-changes neg-reads :added))
             (agg (append (%lower-changes agg-reads :added) (%lower-changes agg-reads :removed)))
             (mode (%phase-mode st s :over-delete (%by-relation retracted) pos neg agg)))
        (when mode
          (%over-delete-auto st s old new retracted pos neg od mode meter
                             (remove-if-not #'%aggregate-dirty-p old))))
      ;; 2. Remove the over-deleted facts, then re-derive them per fact
      ;; (view :NEW).
      (let ((deleted (loop for f being the hash-keys of od collect f))
            (redone '())
            (entered '()))
        (dolist (f deleted)
          (model-remove st f)
          (%note f :removed))
        (dolist (f deleted)
          (when (%derivable-auto-p st rules f)
            (charge-budget meter)
            (model-add st f)
            (%note f :added)
            (push f redone)))
        ;; 3. Insert (view :NEW).
        (dolist (f asserted)
          (unless (in-model-p st f)
            (charge-budget meter)
            (model-add st f)
            (%note f :added)
            (push f entered)))
        (let* ((first (%first-derivations st (append new (remove-if-not #'%aggregate-dirty-p old))
                                          meter))
               (pos (%lower-changes pos-reads :added))
               (neg (%lower-changes neg-reads :removed))
               (mode (%phase-mode st s :insert (%by-relation (append asserted redone first))
                                  pos neg)))
          (when mode
            (%insert-auto st s old rules (append entered redone) first pos neg mode meter)))))))

;;; P7 FRESH LOAD (0.8.0, logic-backend-datalog#20). An UPDATE that only
;;; asserts, into a state whose model is small next to the assertion (a
;;; rules-only program, an empty one, an :ASSUME overlay of either), runs no
;;; incremental maintenance: the relations the new facts reach (%REACH) are
;;; rebuilt from scratch, stratum by stratum, semi-naive, into new RTABs,
;;; with no DRed bookkeeping (no *CHANGE*, no undo log), and the delta is
;;; the difference between the old and the new RTABs. The result is the same
;;; stratified fixpoint, so the same model and delta.

(defvar *fresh-load* t
  "Under :AUTO, may an assertion-only UPDATE rebuild the relations it
reaches from scratch (P7)? Internal; the equivalence tests also run with
NIL.")

(defun %fresh-load-p (st facts reach)
  "Is P7 worth it for asserting FACTS (new base facts, none retracted) into
ST, REACH being their %REACH: at most as many model facts in REACH as
there are FACTS?"
  (and *fresh-load*
       (%auto-p)
       facts
       (let ((budget (length facts))
             (rels (dstate-rels st)))
         (loop for r being the hash-keys of reach
               for tab = (gethash r rels)
               when tab
                 do (decf budget (hash-table-count (rtab-all tab)))
                    (when (minusp budget) (return nil))
               finally (return t)))))

(defun %fresh-load (st facts reach old meter)
  "P7: install new RTABs in ST for every relation of REACH, holding the base
facts there (those of the OLD RTABs, OLD being a function relation -> RTAB
or NIL, that ST holds as base facts, and FACTS, which are added to ST's
BASE) and their stratified fixpoint under the rules whose heads are in
REACH. One charge per fact of FACTS and per derivation. The caller undoes
it on a non-local exit (the RTABs of OLD and the BASE entries of FACTS)."
  (let ((rels (dstate-rels st))
        (*change* nil)
        (*old-removed* nil)
        (groups (make-hash-table :test 'eq :size (max +small-table-size+ (hash-table-count reach)))))
    ;; The base facts of REACH, by relation, FACTS first.
    (dolist (f facts)
      (push f (gethash (car f) groups)))
    (loop for r being the hash-keys of reach
          for tab = (funcall old r)
          when tab
            do (%do-facts (f (rtab-all tab))
                 (when (base-p st f) (push f (gethash r groups)))))
    (loop for r being the hash-keys of reach
          do (let ((group (gethash r groups))
                   (hint (car (gethash r (dstate-sizes st)))))
               (setf (gethash r rels)
                     (make-rtab (max (length group) (or hint 0))))))
    (if (dstate-parent-base st)
        (progn (dolist (f facts) (charge-budget meter))
               (setf (dstate-pending-base st)
                     (if (dstate-pending-base st) (append facts (dstate-pending-base st)) facts)))
        (let ((base (dstate-base st)))
          (dolist (f facts)
            (charge-budget meter)
            (setf (gethash f base) t))))
    (maphash (lambda (r group)
               (let ((tab (gethash r rels)))
                 (dolist (f group) (%rtab-insert tab f))))
             groups)
    ;; Strata in order; each one's rules, then semi-naive rounds over what
    ;; the last round added (as the set-at-a-time insert phase, P3).
    ;; A round's heads go in when it ends (E1); inserting them drops the
    ;; duplicates and the facts already there.
    (dotimes (s (length (dstate-strata st)))
      (let ((rules (remove-if-not (lambda (cr) (gethash (car (crule-head cr)) reach))
                                  (aref (dstate-strata st) s)))
            (heads '()))
        (when rules
          (flet ((collect (cr)
                   (let ((head (comp-head (%crule-compiled cr))))
                     (lambda (env)
                       (charge-budget meter)
                       (push (%instantiate head env) heads)))))
            (dolist (cr rules)
              (%solve-all st (%crule-compiled cr) :new (collect cr)))
            (loop while heads
                  do (let ((entered (loop for h in heads
                                          when (%rtab-insert (gethash (car h) rels) h)
                                            collect h)))
                       (setf heads '())
                       (when entered
                         (let ((deltas (%round-deltas st s entered)))
                           (when (plusp (hash-table-count deltas))
                             (dolist (cr rules)
                               (%join-deltas st cr deltas nil :new (collect cr))))))))))))
    (loop for r being the hash-keys of reach
          do (let ((cell (gethash r (dstate-sizes st))))
               (when cell
                 (setf (car cell) (hash-table-count (rtab-all (gethash r rels)))))))
    (setf (dstate-heights st) nil
          (dstate-cone st) nil)))

(defun %fresh-update (st facts reach meter)
  "BACKEND-UPDATE by P7 on ST (not an overlay's shared relations: REACH
holds none), FACTS new base facts. Returns the DELTA."
  (let* ((rels (dstate-rels st))
         (saved (loop for r being the hash-keys of reach
                      collect (cons r (gethash r rels))))
         (ok nil))
    (unwind-protect
         (progn
           (%fresh-load st facts reach (lambda (r) (cdr (assoc r saved :test #'eq))) meter)
           (setf ok t))
      (unless ok
        (dolist (entry saved)
          (if (cdr entry)
              (setf (gethash (car entry) rels) (cdr entry))
              (remhash (car entry) rels)))
        (dolist (f facts) (remhash f (dstate-base st)))
        (setf (dstate-heights st) nil
              (dstate-cone st) nil)))
    (let ((added '()) (removed '()))
      (dolist (entry saved)
        (let ((new (rtab-all (gethash (car entry) rels)))
              (old (and (cdr entry) (rtab-all (cdr entry)))))
          (%do-facts (f new)
            (unless (and old (gethash f old)) (push f added)))
          (when old
            (%do-facts (f old)
              (unless (gethash f new) (push f removed))))))
      (make-delta :added added :removed removed))))

;;; Query and time steps under :AUTO.

(defun %query-auto (st pattern meter)
  "BACKEND-QUERY under :AUTO: PATTERN compiled and planned once against the
current sizes, the same answers, charges and partial function."
  (let* ((variables (rule-variables pattern))
         (numbering (%numbering variables))
         (body (%compile-body pattern numbering))
         (nvars (hash-table-count numbering))
         (answers '()))
    (setf (budget-meter-partial-function meter) (lambda () answers))
    (let ((plan (%plan st nvars (coerce body 'list) '() (constantly :view) :new)))
      (when plan
        (%run-plan st plan 0 (%env nvars) :new
                   (lambda (env)
                     (push (loop for v in variables
                                 for i from 0
                                 collect (cons v (svref env i)))
                           answers)
                     (charge-budget meter)))))
    answers))

(defun %next-base-auto (st meter)
  "BACKEND-TICK's next base facts under :AUTO: an EQUAL hash table holding
the head of every solution of every :NEXT rule's body in the current model,
one charge per solution."
  (let ((next (make-hash-table :test 'equal :size +small-table-size+)))
    (dolist (cr (dstate-next st) next)
      (let* ((comp (%crule-compiled cr))
             (head (comp-head comp)))
        (%solve-all st comp :new
                    (lambda (env)
                      (charge-budget meter)
                      (setf (gethash (%instantiate head env) next) t)))))))

;;; P5. EXPLAIN heights over the positive cone.

(defun %positive-cone (st relation covered)
  "An EQ set: RELATION and the relations of COVERED (an EQ set already closed,
or NIL), closed under the relations the :NORMAL rules of its relations read
through positive atoms. Negations are not followed: they read the model."
  (let ((cone (make-hash-table :test 'eq :size +small-table-size+))
        (by-head (make-hash-table :test 'eq :size +small-table-size+))
        (work (list relation)))
    (dolist (cr (dstate-normal st))
      (push cr (gethash (car (crule-head cr)) by-head)))
    (when covered
      (maphash (lambda (r v) (declare (ignore v)) (setf (gethash r cone) t)) covered))
    (loop while work
          do (let ((r (pop work)))
               (unless (gethash r cone)
                 (setf (gethash r cone) t)
                 (dolist (cr (gethash r by-head))
                   (loop for c across (comp-body (%crule-compiled cr))
                         when (eq (clit-kind c) :atom)
                           do (push (clit-relation c) work))))))
    cone))

(defun %join-level (st comp k level below upto fn)
  "FN on the solutions of COMP's body at level K (P5): for each positive
literal I whose relation has facts of height K-1 (LEVEL: relation -> RTAB),
I reads those, the earlier positive literals the facts of height <= K-2
(BELOW: relation -> how many) and the later ones those of height <= K-1
(UPTO). Negations read the model."
  (let ((body (comp-body comp))
        (nvars (comp-nvars comp)))
    (dotimes (i (length body))
      (let* ((c (svref body i))
             (d (and (eq (clit-kind c) :atom) (gethash (clit-relation c) level))))
        (when d
          (let ((plan (%plan st nvars (coerce body 'list) '()
                             (lambda (x)
                               (let ((relation (clit-relation x)))
                                 (cond ((eq x c) (cons :delta d))
                                       ((< (clit-index x) i)
                                        (list* :height (- k 2) (gethash relation below 0)))
                                       (t (list* :height (- k 1) (gethash relation upto 0))))))
                             :new)))
            (when plan
              (%run-plan st plan 0 (%env nvars) :new fn))))))))

(defun %cone-heights (st cone)
  "The least heights of %COMPUTE-HEIGHTS for the facts of the relations of
CONE (closed under positive reads), level by level (P5): level 0 is their
base facts; level K finds, by %JOIN-LEVEL, the derivations whose highest
positive premise has height K-1; a rule with no positive atom derives at
level 1 only. Stops at a level that adds nothing."
  (let ((heights (make-hash-table :test 'equal))
        (rules (remove-if-not (lambda (cr) (gethash (car (crule-head cr)) cone))
                              (dstate-normal st)))
        (below (make-hash-table :test 'eq :size +small-table-size+))
        (upto (make-hash-table :test 'eq :size +small-table-size+))
        (level (make-hash-table :test 'eq :size +small-table-size+)))
    (loop for relation being the hash-keys of cone
          do (let ((tab (gethash relation (dstate-rels st)))
                   (base '()))
               (when tab
                 (loop for f being the hash-keys of (rtab-all tab)
                       when (base-p st f)
                         do (setf (gethash f heights) 0)
                            (push f base))
                 (when base
                   (setf (gethash relation upto) (length base)
                         (gethash relation level) (%delta-rtab st relation base))))))
    (let ((*heights* heights))
      (loop for k from 1
            do (let ((fresh '()))
                 (dolist (cr rules)
                   (let* ((comp (%crule-compiled cr))
                          (head (comp-head comp))
                          ;; A height assigned during level K is K, which no
                          ;; source of this level shows (<= K-1).
                          (fn (lambda (env)
                                (let ((h (%instantiate head env)))
                                  (unless (gethash h heights)
                                    (setf (gethash h heights) k)
                                    (push h fresh))))))
                     (if (comp-positive comp)
                         (%join-level st comp k level below upto fn)
                         (when (= k 1)
                           (%solve-all st comp :new fn)))))
                 (when (null fresh)
                   (return))
                 (let ((next-below (make-hash-table :test 'eq :size +small-table-size+))
                       (groups (make-hash-table :test 'eq :size +small-table-size+)))
                   (maphash (lambda (relation n) (setf (gethash relation next-below) n)) upto)
                   (dolist (f fresh)
                     (push f (gethash (car f) groups))
                     (incf (gethash (car f) upto 0)))
                   (setf below next-below
                         level (make-hash-table :test 'eq :size +small-table-size+))
                   (maphash (lambda (relation facts)
                              (setf (gethash relation level) (%delta-rtab st relation facts)))
                            groups)))))
    heights))

(defun %heights-auto (st fact)
  "The least-height table %PROVE reads for FACT under :AUTO (P5): the same
heights as %COMPUTE-HEIGHTS for every relation in the positive cone of
FACT's relation, computed semi-naively level by level and cached in the
state, with the relations it covers, until the next write (%LOG,
WITH-TRANSACTION). A base fact needs none: %PROVE gives it its base proof."
  (let ((cache (dstate-cone st)))
    (cond ((base-p st fact)
           (if cache (cdr cache) (make-hash-table :test 'equal :size 1)))
          ((and cache (gethash (car fact) (car cache)))
           (cdr cache))
          (t (let ((cone (%positive-cone st (car fact) (and cache (car cache)))))
               (let ((cache (cons cone (%cone-heights st cone))))
                 (%publish (dstate-cone st) cache)
                 (cdr cache)))))))

(unless *logic-backend*
  (setf *logic-backend* (make-datalog-backend)))
