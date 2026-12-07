(in-package #:logic-backend-datalog/tests)

;;; The DRed model (tests/spec/dred.lisp, issue #10) against the backend.
;;;
;;; - tests/spec/Dred.qnt is the model emitted to Quint; it must match the
;;;   DEFSPEC (regenerate with SPEC-BACKEND-QUINT:EMIT-TO-STRING, never by hand).
;;; - tests/spec/traces/dred_*.itf.json are `quint run --mbt` traces of it,
;;;   frozen: every step (UPDATE, ADD-RULES, TICK) is replayed on a program
;;;   of this backend and the base facts, the rule groups, the model and the
;;;   delta must equal the trace's, under :REFERENCE and under :AUTO in each
;;;   threshold regime. No Quint or Java needed.
;;; - broken-no-rederive.itf.json comes from the model with the re-derive
;;;   phase removed; it must diverge.
;;; - With quint installed, fresh traces are simulated and replayed as well.
;;;
;;; Model checking runs locally, not in the test-op (README):
;;;   quint verify tests/spec/Dred.qnt --backend tlc --invariants ...

(setup
  (process-backend-uiop:use-uiop-process-backend)
  (json-backend-jzon:use-jzon-backend))

(defparameter *spec-directory*
  (asdf:system-relative-pathname "logic-backend-datalog" "tests/spec/"))

(defun spec-file (name)
  (merge-pathnames name *spec-directory*))

(defun file-text (pathname)
  "PATHNAME as UTF-8, without CR (a Windows checkout has CRLF)."
  (with-open-file (in pathname :external-format :utf-8)
    (let* ((text (make-string (file-length in)))
           (n (read-sequence text in)))
      (remove #\Return (subseq text 0 n)))))

(defun frozen-traces ()
  (mapcar #'spec-protocol.itf:read-itf
          (sort (directory (merge-pathnames "traces/dred_*.itf.json" *spec-directory*))
                #'string< :key #'namestring)))

;;; Model values <-> logic-protocol forms. A fact is ("rel" a1 a2), a2 = 0
;;; for a unary relation; in rules, -1 -2 -3 are ?x ?y ?z.

(defun spec-relation (name)
  (intern (string-upcase name) '#:logic-backend-datalog/tests))

(defun spec-term (v)
  (case v (-1 '?x) (-2 '?y) (-3 '?z) (t v)))

(defun spec-atom (tuple)
  (destructuring-bind (rel a1 a2) tuple
    (if (eql a2 0)
        (list (spec-relation rel) (spec-term a1))
        (list (spec-relation rel) (spec-term a1) (spec-term a2)))))

(defun atom-spec (fact)
  (destructuring-bind (rel a1 &optional (a2 0)) fact
    (list (string-downcase (symbol-name rel)) a1 a2)))

(defun facts-set (facts)
  (apply #'spec-protocol:make-set (mapcar #'atom-spec facts)))

(defun set-atoms (set)
  "The facts of a model set, sorted so the calls are reproducible."
  (sort (mapcar #'spec-atom (spec-protocol:set-elements set)) #'string< :key #'prin1-to-string))

(defun spec-rule-form (rule)
  (let* ((head (spec-atom (spec-protocol:rec-field rule :head)))
         (pos (set-atoms (spec-protocol:rec-field rule :pos)))
         (neg (set-atoms (spec-protocol:rec-field rule :neg)))
         (body (append pos (mapcar (lambda (a) (list 'not a)) neg))))
    `(rule ,(if (minusp (spec-protocol:rec-field rule :group)) `(next ,head) head) :- ,@body)))

(defun group-rules (&rest groups)
  "The model's rules of GROUPS as logic-protocol forms, in a fixed order."
  (sort (loop for r in (spec-protocol:set-elements (logic-backend-datalog/spec:rules))
              when (member (spec-protocol:rec-field r :group) groups)
                collect (spec-rule-form r))
        #'string< :key #'prin1-to-string))

;;; The driver: the SUT is a program on this backend.

(defstruct dred-sut program groups (delta (make-delta)))

(defclass dred-driver (spec-protocol.mbt:mbt-driver) ())

(defmethod spec-protocol.mbt:mbt-init ((d dred-driver) state)
  (let ((groups (spec-protocol:set-elements (spec-protocol.itf:state-value state "groups"))))
    (make-dred-sut
     :groups groups
     :program (make-program :backend (make-datalog-backend)
                            :rules (apply #'group-rules 0 -1 groups)
                            :facts (set-atoms (spec-protocol.itf:state-value state "base"))
                            :budget :unlimited))))

(defun trace-pick (picks name)
  (let ((cell (assoc name picks)))
    (unless cell (error "trace has no pick ~S" name))
    (cdr cell)))

(defmethod spec-protocol.mbt:mbt-apply ((d dred-driver) sut action picks state)
  (declare (ignore state))
  (let ((p (dred-sut-program sut)))
    (setf (dred-sut-delta sut)
          (cond ((string= action "update")
                 (update p :assert (set-atoms (trace-pick picks :assert-set))
                           :retract (set-atoms (trace-pick picks :retract-set))
                           :budget :unlimited))
                ((string= action "addRules")
                 (let ((g (trace-pick picks :group)))
                   (push g (dred-sut-groups sut))
                   (add-rules p (group-rules g) :budget :unlimited)))
                ((string= action "tick") (tick p :budget :unlimited))
                (t (error "unmapped action ~A" action))))))

(defmethod spec-protocol.mbt:mbt-observe ((d dred-driver) sut)
  (let ((p (dred-sut-program sut))
        (delta (dred-sut-delta sut)))
    `(("base" . ,(facts-set (program-base-facts p)))
      ("groups" . ,(apply #'spec-protocol:make-set (dred-sut-groups sut)))
      ("model" . ,(facts-set (program-facts p)))
      ("deltaAdded" . ,(facts-set (delta-added delta)))
      ("deltaRemoved" . ,(facts-set (delta-removed delta))))))

(defun replay (trace)
  "Replay TRACE on a fresh program; :OK, or the first divergence as
(STEP ACTION VARIABLE)."
  (handler-case (nth-value 1 (spec-protocol.mbt:replay-trace (make-instance 'dred-driver) trace))
    (spec-protocol:spec-conformance-divergence (c)
      (list (spec-protocol:divergence-step-index c)
            (spec-protocol:divergence-action c)
            (spec-protocol:divergence-variable c)))))

(defun trace-steps (traces)
  (loop for tr in traces sum (1- (length (spec-protocol.itf:trace-states tr)))))

(defun trace-actions (traces)
  (let ((actions '()))
    (dolist (tr traces (sort actions #'string<))
      (dolist (s (rest (spec-protocol.itf:trace-states tr)))
        (pushnew (spec-protocol.itf:state-action-taken s) actions :test #'string=)))))

;;; Tests

(deftest dred-spec-emits-the-golden-quint
  (ok (string= (spec-backend-quint:emit-to-string (spec-protocol:find-spec 'logic-backend-datalog/spec:dred))
               (file-text (spec-file "Dred.qnt")))
      "tests/spec/Dred.qnt is the DEFSPEC emitted"))

(deftest dred-program-loads
  ;; Every rule of the model is a safe, stratified rule of this backend.
  (let ((p (make-program :backend (make-datalog-backend)
                         :rules (group-rules 0 1 2 -1) :budget :unlimited)))
    (ok (= 16 (length (program-rules p))))))

(deftest frozen-traces-cover-the-actions
  (let ((traces (frozen-traces)))
    (ok (= 12 (length traces)))
    (ok (equal '("addRules" "tick" "update") (trace-actions traces)))
    (ok (some (lambda (tr)
                (some (lambda (s) (spec-protocol.itf:state-value s "rederivedSome"))
                      (spec-protocol.itf:trace-states tr)))
              traces)
        "some step re-derives an over-deleted fact")))

(deftest-parametrize frozen-traces-replay
    ((regime) (:reference) (:default) (:always) (:never))
  (let ((traces (frozen-traces)))
    (flet ((run ()
             (mapcar #'replay traces)))
      (let ((results (if (eq regime :reference)
                         (with-strategy (:reference) (run))
                         (call-in-regime regime #'run))))
        (ok (every (lambda (r) (eq r :ok)) results)
            (format nil "~A: ~D traces, ~D steps replay clean: ~S"
                    regime (length traces) (trace-steps traces) results))))))

(deftest broken-model-trace-diverges
  ;; The trace of the model without re-derive drops a fact the backend keeps.
  (let ((r (replay (spec-protocol.itf:read-itf (spec-file "traces/broken-no-rederive.itf.json")))))
    (ok (consp r) (format nil "diverges: ~S" r))
    (ok (and (eql (first r) 5) (equal (second r) "update")
             (member (third r) '("model" "deltaAdded" "deltaRemoved") :test #'equal))
        "at the update that loses a fact with a second derivation")))

(deftest fresh-traces-replay
  (if (spec-backend-quint:quint-available-p)
      (let* ((result (spec-protocol:simulate 'logic-backend-datalog/spec:dred
                                             :invariants :all :n-traces 4 :max-samples 4
                                             :max-steps 15))
             (traces (spec-protocol:result-traces result)))
        (ok (eq :ok (spec-protocol:result-status result)) "quint run: no invariant violated")
        (ok (= 4 (length traces)))
        (dolist (strategy '(:auto :reference))
          (ok (every (lambda (tr) (eq :ok (with-strategy (strategy) (replay tr)))) traces)
              (format nil "~A: fresh traces (seed ~A) replay clean" strategy
                      (spec-protocol:result-seed result)))))
      (skip "quint not installed")))

