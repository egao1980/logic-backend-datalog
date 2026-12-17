(in-package #:logic-backend-datalog/tests)

;;; Bounded evaluation of outside rules and facts (2026-12-17 review,
;;; egao1980/cl-stack#892): glob is not exponential (#23), and the budget
;;; stops a join that produces nothing (#24).

(defun %elapsed (thunk)
  (let ((t0 (get-internal-real-time)))
    (values (funcall thunk)
            (/ (- (get-internal-real-time) t0) internal-time-units-per-second))))

(defun %glob-holds-p (pattern string)
  (let ((p (make-program :backend (make-datalog-backend)
                         :facts (list (list 'pat pattern) (list 'str string))
                         :budget :unlimited)))
    (not (null (query p '(and (pat ?p) (str ?s) (glob ?p ?s)) :budget :unlimited)))))

(deftest glob-semantics
  (dolist (case '(("*" "" t) ("*" "abc" t) ("" "" t) ("" "a" nil)
                  ("a?c" "abc" t) ("a?c" "ac" nil) ("a*c" "abbbc" t) ("a*c" "abbb" nil)
                  ("*/node_modules/*" "/x/node_modules/y" t) ("*.lisp" "a.lisp.bak" nil)
                  ("**a" "ba" t) ("a*b*c" "aXbYbZc" t) ("a*b*c" "acb" nil)
                  ("?*?" "ab" t) ("?*?" "a" nil) ("*a*" "bbb" nil)))
    (destructuring-bind (pattern string expected) case
      (ok (eq expected (%glob-holds-p pattern string))
          (format nil "(glob ~S ~S) = ~S" pattern string expected)))))

(deftest glob-is-not-exponential
  "#23: a 4-star pattern against a long non-matching string."
  (let ((s (with-output-to-string (o) (dotimes (i 6000) (write-string "/node_modules/bin" o)))))
    (multiple-value-bind (holds seconds)
        (%elapsed (lambda () (%glob-holds-p "*/node_modules/*/bin/*/x" s)))
      (ok (not holds))
      (ok (< seconds 1) (format nil "~D chars in ~,3F s" (length s) seconds)))))

(deftest budget-bounds-an-empty-join
  "#24: a body whose last filter always fails is still charged."
  (let ((p (make-program :backend (make-datalog-backend)
                         :facts (loop for i below 70 collect (list 'p i))
                         :budget :unlimited)))
    (multiple-value-bind (c seconds)
        (%elapsed (lambda ()
                    (handler-case
                        (query p '(and (p ?a) (p ?b) (p ?c) (p ?d) (< ?d ?a) (< ?a ?d))
                               :budget (make-budget :steps 10 :seconds 0.01))
                      (logic-budget-exceeded (c) c))))
      (ok (typep c 'logic-budget-exceeded) "the step or time limit stops it")
      (ok (< seconds 0.3) (format nil "stopped after ~,3F s" seconds)))
    (ok (handler-case
            (progn (query p '(and (p ?a) (p ?b) (p ?c) (p ?d) (< ?d ?a) (< ?a ?d))
                          :budget (make-budget :steps 1000))
                   nil)
          (logic-budget-exceeded () t))
        "steps alone stop it too (the default budget has no seconds)")
    (ok (null (handler-bind ((logic-budget-exceeded #'continue))
                (query p '(and (p ?a) (p ?b) (< ?b ?a) (< ?a ?b)) :budget (make-budget :steps 10))))
        "CONTINUE keeps going to the same answer")))

(deftest budget-bounds-an-empty-rule-body
  "#24 through ADD-RULES: the derivation pass is charged per candidate too."
  (let ((p (make-program :backend (make-datalog-backend)
                         :facts (loop for i below 70 collect (list 'p i))
                         :budget :unlimited)))
    (ok (handler-case
            (progn (add-rule p '(rule (q ?a) :- (p ?a) (p ?b) (p ?c) (p ?d) (< ?d ?a) (< ?a ?d))
                             :budget (make-budget :steps 10 :seconds 0.01))
                   nil)
          (logic-budget-exceeded () t)))))
