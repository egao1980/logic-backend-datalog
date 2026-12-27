(defsystem "logic-backend-datalog"
  :version "0.8.2"
  :description "Pure-Lisp Datalog backend for logic-protocol: semi-naive, incremental (DRed), stratified negation, time steps"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ((:version "logic-protocol" "0.8.0")
               (:version "atomic-protocol" "0.2.0"))
  :serial t
  :pathname "src"
  :components ((:file "package")
               (:file "backend"))
  :in-order-to ((test-op (test-op "logic-backend-datalog/tests"))))

(defsystem "logic-backend-datalog/spec"
  :description "The DRed model (tests/spec/dred.lisp): a spec-protocol DEFSPEC of the incremental maintenance, emitted to Quint as tests/spec/Dred.qnt"
  :depends-on ((:version "spec-protocol" "0.1.1"))
  :pathname "tests/spec"
  :serial t
  :components ((:file "package")
               (:file "dred")))

;;; 0.5.0: the DRed model's trace replay on this backend (public; was
;;; internal to the tests, logic-backend-datalog#16).
(defsystem "logic-backend-datalog/replay"
  :depends-on ("logic-backend-datalog" "logic-backend-datalog/spec"
               (:version "spec-protocol" "0.1.1") "json-backend-jzon")
  :pathname "src"
  :components ((:file "replay")))

(defsystem "logic-backend-datalog/tests"
  :description "logic-protocol's own tests and conformance suite on this backend, plus Datalog-specific tests: incremental cost, :AUTO = :REFERENCE equivalence, benchmarks"
  :depends-on ("logic-backend-datalog" "logic-protocol/tests" "logic-protocol/conformance"
               "bordeaux-threads" (:version "rove" "0.15.1")
               (:version "rove-fixtures" "0.1.2")
               "logic-backend-datalog/spec" "logic-backend-datalog/replay" (:version "spec-backend-quint" "0.1.1")
               "process-backend-uiop" "json-backend-jzon")
  :pathname "tests"
  :serial t
  :components ((:file "package")
               (:file "support")
               (:file "backend-test")
               (:file "budget-test")
               (:file "incremental-cost-test")
               (:file "equivalence-test")
               (:file "perf-test")
               (:file "year-model-test")
               (:file "fresh-load-test")
               (:file "concurrency-test")
               (:file "spec-test"))
  :perform (test-op (o c)
             ;; One verdict for the slice: the protocol's tests (mock
             ;; backend), the conformance suite on this backend, this
             ;; repo's tests. Everything runs on the default evaluator
             ;; (:AUTO); the equivalence tests and benchmarks also run
             ;; :REFERENCE themselves.
             (let ((ok (progv (list (find-symbol* :*logic-backend* :logic-protocol))
                           (list (symbol-call :logic-backend-datalog :make-datalog-backend))
                         (symbol-call :rove :run
                                      (list "logic-protocol/tests" "logic-protocol/conformance" c)))))
               (unless ok
                 (error "tests failed for ~A" (component-name c))))))
