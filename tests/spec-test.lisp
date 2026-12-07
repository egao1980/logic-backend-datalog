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

;;; The driver is public since 0.5.0: logic-backend-datalog/replay
;;; (src/replay.lisp). REPLAY here returns the first divergence as data.

(defun frozen-traces ()
  (logic-backend-datalog/replay:read-dred-traces))

(defun group-rules (&rest groups)
  (apply #'logic-backend-datalog/replay:group-rules groups))

(defun replay (trace)
  "Replay TRACE on a fresh program under the current evaluator; :OK, or the
first divergence as (STEP ACTION VARIABLE)."
  (handler-case (nth-value 1 (spec-protocol.mbt:replay-trace
                              (make-instance 'logic-backend-datalog/replay:dred-driver) trace))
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


;;; 0.5.0 (logic-backend-datalog#16): the public replay entry points
(deftest dred-public-replay
  (let ((traces (logic-backend-datalog/replay:read-dred-traces)))
    (ok (= 12 (length (logic-backend-datalog/replay:dred-trace-files))))
    (ok (= 12 (logic-backend-datalog/replay:replay-dred-traces :traces traces)) ":auto")
    (ok (= 12 (logic-backend-datalog/replay:replay-dred-traces :traces traces :strategy :reference))
        ":reference")
    (ok (= 12 (logic-backend-datalog/replay:replay-dred-traces :traces traces :regime :never))
        ":auto, every phase per fact"))
  (let ((index nil))
    (ok (eq :aborted
            (handler-bind ((spec-protocol:spec-conformance-divergence
                             (lambda (c)
                               (setf index (spec-protocol:divergence-step-index c))
                               (invoke-restart 'spec-protocol:abort-trace))))
              (logic-backend-datalog/replay:replay-dred-trace
               (logic-backend-datalog/replay:read-broken-trace))))
        "the broken model's trace diverges")
    (ok (eql 5 index) "at state 5")))
