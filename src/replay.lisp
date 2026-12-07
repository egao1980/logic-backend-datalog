;;;; logic-backend-datalog/replay (0.5.0, logic-backend-datalog#16): replay the
;;;; DRed model's traces (logic-backend-datalog/spec, tests/spec/traces/) on
;;;; this backend. Was internal to logic-backend-datalog/tests.
;;;;
;;;; DRED-DRIVER: an MBT driver (spec-protocol.mbt). The SUT is a program of
;;;; this backend: each trace step (update, addRules, tick) is run on it, and
;;;; the base facts, the rule groups, the model and the delta are compared
;;;; with the trace's.
;;;;
;;;; (dred-trace-files), (read-dred-traces): the 12 frozen traces, in name order.
;;;; (broken-trace-file), (read-broken-trace): the trace of a broken model with
;;;;     no re-derive phase; it diverges at state 5.
;;;; (replay-dred-trace trace &key strategy regime) -> :OK; a divergence
;;;;     signals SPEC-CONFORMANCE-DIVERGENCE (CONTINUE, ABORT-TRACE as
;;;;     REPLAY-TRACE).
;;;; (replay-dred-traces &key traces strategy regime) -> how many traces
;;;;     replayed to the end.
;;;; STRATEGY: :AUTO (default) or :REFERENCE, the backend's evaluator. REGIME,
;;;; under :AUTO: NIL or :DEFAULT (the shipped thresholds), :ALWAYS (every
;;;; phase set-at-a-time) or :NEVER (every phase per fact).
;;;;
;;;; Model values: a fact is ("rel" a1 a2), a2 = 0 for a unary relation; in
;;;; rules -1 -2 -3 are ?x ?y ?z. Relations are symbols of this package.

(defpackage #:logic-backend-datalog/replay
  (:use #:cl #:logic-protocol #:logic-backend-datalog)
  (:export #:dred-driver
           #:dred-trace-files
           #:read-dred-traces
           #:broken-trace-file
           #:read-broken-trace
           #:replay-dred-trace
           #:replay-dred-traces
           #:group-rules
           #:dred-sut
           #:dred-sut-program))

(in-package #:logic-backend-datalog/replay)

;;; ---------------------------------------------------------------- traces

(defun %spec-directory ()
  (asdf:system-relative-pathname "logic-backend-datalog" "tests/spec/"))

(defun dred-trace-files ()
  "The frozen DRed traces, in name order."
  (sort (directory (merge-pathnames "traces/dred_*.itf.json" (%spec-directory)))
        #'string< :key #'namestring))

(defun read-dred-traces ()
  (mapcar #'spec-protocol.itf:read-itf (dred-trace-files)))

(defun broken-trace-file ()
  (merge-pathnames "traces/broken-no-rederive.itf.json" (%spec-directory)))

(defun read-broken-trace ()
  (spec-protocol.itf:read-itf (broken-trace-file)))

;;; ------------------------------------------- model values <-> forms

(defun %relation (name)
  (intern (string-upcase name) '#:logic-backend-datalog/replay))

(defun %term (v)
  (case v (-1 '?x) (-2 '?y) (-3 '?z) (t v)))

(defun %atom (tuple)
  (destructuring-bind (rel a1 a2) tuple
    (if (eql a2 0)
        (list (%relation rel) (%term a1))
        (list (%relation rel) (%term a1) (%term a2)))))

(defun %atom-spec (fact)
  (destructuring-bind (rel a1 &optional (a2 0)) fact
    (list (string-downcase (symbol-name rel)) a1 a2)))

(defun %facts-set (facts)
  (apply #'spec-protocol:make-set (mapcar #'%atom-spec facts)))

(defun %set-atoms (set)
  "The facts of a model set, sorted so the calls are reproducible."
  (sort (mapcar #'%atom (spec-protocol:set-elements set)) #'string< :key #'prin1-to-string))

(defun %rule-form (rule)
  (let* ((head (%atom (spec-protocol:rec-field rule :head)))
         (pos (%set-atoms (spec-protocol:rec-field rule :pos)))
         (neg (%set-atoms (spec-protocol:rec-field rule :neg)))
         (body (append pos (mapcar (lambda (a) (list 'not a)) neg))))
    `(rule ,(if (minusp (spec-protocol:rec-field rule :group)) `(next ,head) head) :- ,@body)))

(defun group-rules (&rest groups)
  "The model's rules of GROUPS as logic-protocol forms, in a fixed order."
  (sort (loop for r in (spec-protocol:set-elements (logic-backend-datalog/spec:rules))
              when (member (spec-protocol:rec-field r :group) groups)
                collect (%rule-form r))
        #'string< :key #'prin1-to-string))

;;; ---------------------------------------------------------------- driver

(defstruct dred-sut program groups (delta (make-delta)))

(defclass dred-driver (spec-protocol.mbt:mbt-driver) ()
  (:documentation "Replays logic-backend-datalog/spec traces on a program of this backend."))

(defmethod spec-protocol.mbt:mbt-init ((d dred-driver) state)
  (let ((groups (spec-protocol:set-elements (spec-protocol.itf:state-value state "groups"))))
    (make-dred-sut
     :groups groups
     :program (make-program :backend (make-datalog-backend)
                            :rules (apply #'group-rules 0 -1 groups)
                            :facts (%set-atoms (spec-protocol.itf:state-value state "base"))
                            :budget :unlimited))))

(defun %pick (picks name)
  (let ((cell (assoc name picks)))
    (unless cell
      (error 'spec-protocol:spec-error :message (format nil "trace step has no pick ~(~a~)" name)))
    (cdr cell)))

(defmethod spec-protocol.mbt:mbt-apply ((d dred-driver) sut action picks state)
  (declare (ignore state))
  (let ((p (dred-sut-program sut)))
    (setf (dred-sut-delta sut)
          (cond ((string= action "update")
                 (update p :assert (%set-atoms (%pick picks :assert-set))
                           :retract (%set-atoms (%pick picks :retract-set))
                           :budget :unlimited))
                ((string= action "addRules")
                 (let ((g (%pick picks :group)))
                   (push g (dred-sut-groups sut))
                   (add-rules p (group-rules g) :budget :unlimited)))
                ((string= action "tick") (tick p :budget :unlimited))
                (t (error 'spec-protocol:spec-error
                          :message (format nil "unmapped DRed action ~a" action)))))))

(defmethod spec-protocol.mbt:mbt-observe ((d dred-driver) sut)
  (let ((p (dred-sut-program sut))
        (delta (dred-sut-delta sut)))
    `(("base" . ,(%facts-set (program-base-facts p)))
      ("groups" . ,(apply #'spec-protocol:make-set (dred-sut-groups sut)))
      ("model" . ,(%facts-set (program-facts p)))
      ("deltaAdded" . ,(%facts-set (delta-added delta)))
      ("deltaRemoved" . ,(%facts-set (delta-removed delta))))))

;;; ---------------------------------------------------------------- replay

(defun %call-with-evaluator (strategy regime thunk)
  (check-type strategy (member :auto :reference))
  (check-type regime (member nil :default :always :never))
  (let ((logic-backend-datalog::*strategy* strategy))
    (ecase regime
      ((nil :default) (funcall thunk))
      (:always (let ((logic-backend-datalog::*set-at-a-time-ratio* 0)
                     (logic-backend-datalog::*set-at-a-time-minimum* 1))
                 (funcall thunk)))
      (:never (let ((logic-backend-datalog::*set-at-a-time-ratio* nil)
                    (logic-backend-datalog::*set-at-a-time-minimum* nil))
                (funcall thunk))))))

(defun replay-dred-trace (trace &key (strategy :auto) regime)
  "Replay TRACE on a fresh program: :OK (or :ABORTED). A divergence signals
SPEC-CONFORMANCE-DIVERGENCE."
  (%call-with-evaluator
   strategy regime
   (lambda () (nth-value 1 (spec-protocol.mbt:replay-trace (make-instance 'dred-driver) trace)))))

(defun replay-dred-traces (&key (traces (read-dred-traces)) (strategy :auto) regime)
  "Replay TRACES; the number that replayed to the end. A divergence signals."
  (count :ok (mapcar (lambda (trace) (replay-dred-trace trace :strategy strategy :regime regime))
                     traces)))
