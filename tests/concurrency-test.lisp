(in-package #:logic-backend-datalog/tests)

;;; logic-backend-datalog#11: concurrent :ASSUME reads through NOT. One
;;; program, 8 threads x 200 calls; each assumes one edge that makes one
;;; node reachable, so CUT-OFF (under NOT) loses exactly that node.

(defparameter *cut-off-rules*
  '((rule (reach ?x ?y) :- (edge ?x ?y))
    (rule (reach ?x ?z) :- (reach ?x ?y) (edge ?y ?z))
    (rule (cut-off ?x) :- (node ?x) (not (reach start ?x)))))

(defparameter *cut-off-nodes* '(x0 x1 x2 x3 x4 x5 x6 x7 x8 x9))

(defun cut-off-program ()
  (make-program :backend (make-datalog-backend)
                :rules *cut-off-rules*
                :facts (append '((edge start n1) (edge n1 n2) (edge n2 n3)
                                 (edge n3 n4) (edge n4 n5))
                               (mapcar (lambda (x) (list 'node x)) *cut-off-nodes*))))

(defun cut-off-wrong-p (p x)
  "NIL when every read of P with (EDGE N5 X) assumed is right."
  (let ((assume (list (list 'edge 'n5 x))))
    (not (and (= 9 (length (query p '(cut-off ?x) :assume assume)))
              (not (holds-p p (list 'cut-off x) :assume assume))
              (holds-p p (list 'reach 'start x) :assume assume)
              (typep (explain p (list 'cut-off x) :assume assume) 'why-not)
              (typep (explain p (list 'reach 'start x) :assume assume) 'proof)))))

(defun count-wrong-in-threads (p threads calls)
  "Wrong reads of P from THREADS threads of CALLS calls each, on the
evaluator of the calling thread."
  (let* ((strategy logic-backend-datalog::*strategy*)
         (lock (bt:make-lock))
         (wrong 0)
         (ts (loop for k below threads
                   collect (let ((k k))
                             (bt:make-thread
                              (lambda ()
                                (with-strategy (strategy)
                                 (dotimes (i calls)
                                  (when (handler-case
                                            (cut-off-wrong-p
                                             p (nth (mod (+ k i) 10) *cut-off-nodes*))
                                          (error () t))
                                    (bt:with-lock-held (lock) (incf wrong)))))))))))
    (mapc #'bt:join-thread ts)
    wrong))

(deftest concurrent-assume-through-not
  (dolist (strategy '(:auto :reference))
    (with-strategy (strategy)
      (let* ((p (cut-off-program))
             (model (program-facts p)))
        (ok (notany (lambda (x) (cut-off-wrong-p p x)) *cut-off-nodes*)
            (format nil "~S: one thread" strategy))
        (dotimes (run 3)
          (let ((wrong (count-wrong-in-threads p 8 200)))
            (ok (zerop wrong)
                (format nil "~S run ~D: 8 x 200 calls, ~D wrong" strategy run wrong))))
        (ok (equal (program-facts p) model) "the program is unchanged")))))

;;; #22: the write barrier of %PUBLISH, on every Lisp.

(deftest published-values-are-complete
  (let* ((done nil)
         (torn 0)
         (cell (list (make-array 64 :initial-element 0)))
         (reader (bt:make-thread
                  (lambda ()
                    (loop until done
                          do (let ((v (car cell)))
                               (unless (every (lambda (x) (eql x (svref v 0))) v)
                                 (incf torn))))))))
    (loop for n from 1 to 20000
          do (logic-backend-datalog::%publish (car cell)
                                              (make-array 64 :initial-element n)))
    (setf done t)
    (bt:join-thread reader)
    (ok (zerop torn))
    (ok (eql 20000 (svref (car cell) 0)) "the last value stays")
    (ok (eql 7 (logic-backend-datalog::%publish (car cell) 7)) "like SETF, the value is returned")))
