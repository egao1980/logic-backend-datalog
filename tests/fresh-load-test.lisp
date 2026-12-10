(in-package #:logic-backend-datalog/tests)

;;; P7 (0.8.0, logic-backend-datalog#20): an assertion-only update into a
;;; small model rebuilds the relations it reaches from scratch. It must give
;;; what incremental maintenance gives: the same delta, model, base facts
;;; and explanations, on random programs; leave the program as it was on a
;;; non-local exit; and keep :ASSUME reads thread-safe.

(defun fresh-load-difference (seed)
  "Load a random batch into a random rules-only program with P7 and
without, then run the same few updates on both. NIL when they agree, else
the first difference."
  (let* ((rng (make-rng seed))
         (rules (append (random-program-rules rng) (and (chance rng 3) *next-rules*)))
         (facts (random-batch rng (+ 10 (funcall rng 40))))
         (fresh (with-strategy (:auto) (make-program :rules rules :budget :unlimited)))
         (incremental (with-strategy (:auto) (make-program :rules rules :budget :unlimited))))
    (loop for step from 0 below 5
          for op = (if (zerop step)
                       (list facts '())
                       (list (random-batch rng (pick rng '(0 1 3 8 40)))
                             (random-retraction rng (program-base-facts incremental))))
          do (let ((d1 (with-strategy (:auto)
                         (with-fresh-load (t)
                           (update fresh :assert (first op) :retract (second op) :budget :unlimited))))
                   (d2 (with-strategy (:auto)
                         (with-fresh-load (nil)
                           (update incremental :assert (first op) :retract (second op)
                                               :budget :unlimited)))))
               (flet ((fail (what &rest details)
                        (return-from fresh-load-difference (list* :step step what details))))
                 (unless (equal (delta-sexp d1) (delta-sexp d2))
                   (fail :delta (delta-sexp d1) (delta-sexp d2)))
                 (unless (equal (program-facts fresh) (program-facts incremental))
                   (fail :model))
                 (unless (equal (program-base-facts fresh) (program-base-facts incremental))
                   (fail :base-facts))
                 (dolist (f (append (program-facts incremental) (absent-atoms rng incremental 4)))
                   (unless (equal (explanation-sexp (explain fresh f))
                                  (explanation-sexp (explain incremental f)))
                     (fail :explain f))))))
    ;; :ASSUME on the rules-only program (P7 on an overlay) = the loaded one.
    (let ((p (with-strategy (:auto) (make-program :rules rules :budget :unlimited)))
          (loaded (with-strategy (:auto)
                    (with-fresh-load (nil) (make-program :rules rules :facts facts :budget :unlimited)))))
      (dolist (r (relation-names))
        (let ((pattern (cons r (loop repeat (relation-arity r) for v in *pool* collect v))))
          (unless (equal (with-strategy (:auto) (query p pattern :assume facts :budget :unlimited))
                         (with-strategy (:auto) (query loaded pattern :budget :unlimited)))
            (return-from fresh-load-difference (list :assume r)))))
      (unless (null (program-facts p :relation 'b0))
        (return-from fresh-load-difference (list :assume-wrote))))
    nil))

(deftest-parametrize fresh-load-equals-incremental
    ((seed) (1) (2) (3) (4) (5) (6) (7) (8) (9) (10) (11) (12) (13) (14) (15) (16))
  (let ((failure (fresh-load-difference seed)))
    (ok (null failure) (format nil "seed ~D: ~S" seed failure))))

(deftest fresh-load-is-taken
  ;; The year model's first load and :ASSUME take P7; one fact into the
  ;; loaded model does not.
  (with-strategy (:auto)
    (let* ((facts (year-facts 2024))
           (p (make-program :rules *year-rules* :budget :unlimited))
           (modes (collecting-modes (m) (update p :assert facts :budget :unlimited))))
      (ok (null modes) "no incremental phase for the load")
      (ok (collecting-modes (m) (update p :assert '((suppressed 2024128)) :budget :unlimited))
          "one fact into the loaded model is maintained incrementally")
      (ok (null (collecting-modes (m) (year-status (make-program :rules *year-rules*
                                                                 :budget :unlimited)
                                                   facts)))
          "nor for :assume on the rules-only program"))))

(deftest fresh-load-rolls-back
  ;; A budget exceeded half-way through P7: USE-VALUE abandons the update
  ;; and the program is as before.
  (with-strategy (:auto)
    (let* ((p (make-program :rules *year-rules* :budget :unlimited))
           (before (program-facts p))
           (result (handler-bind ((logic-budget-exceeded
                                    (lambda (c) (declare (ignore c)) (invoke-restart 'use-value :gave-up))))
                     (update p :assert (year-facts 2024) :budget 2000))))
      (ok (eq result :gave-up))
      (ok (equal (program-facts p) before) "the model is unchanged")
      (ok (null (program-base-facts p)) "no base fact was kept")
      (ok (equal (query (make-program :rules *year-rules* :facts (year-facts 2024) :budget :unlimited)
                        '(day-status ?d ?n) :budget :unlimited)
                 (progn (update p :assert (year-facts 2024) :budget :unlimited)
                        (query p '(day-status ?d ?n) :budget :unlimited)))
          "and loads correctly afterwards"))))

(deftest concurrent-year-models
  ;; One shared rules-only program, 8 threads each building 20 year models
  ;; by :ASSUME (P7 on overlays): every answer as built alone.
  (with-strategy (:auto)
    (let* ((p (make-program :rules *year-rules* :budget :unlimited))
           (years '(2019 2020 2021 2022 2023 2024 2025 2026))
           (expected (mapcar (lambda (y) (cons y (year-status p (year-facts y)))) years))
           (facts (mapcar (lambda (y) (cons y (year-facts y))) years))
           (lock (bt:make-lock))
           (wrong 0)
           (threads (loop for k below 8
                          collect (let ((k k))
                                    (bt:make-thread
                                     (lambda ()
                                       (with-strategy (:auto)
                                         (dotimes (i 20)
                                           (let ((y (nth (mod (+ k i) 8) years)))
                                             (unless (handler-case
                                                         (equal (year-status p (cdr (assoc y facts)))
                                                                (cdr (assoc y expected)))
                                                       (error () nil))
                                               (bt:with-lock-held (lock) (incf wrong))))))))))))
      (mapc #'bt:join-thread threads)
      (ok (zerop wrong) (format nil "8 x 20 year models, ~D wrong" wrong))
      (ok (null (program-facts p :relation 'day)) "the shared program is unchanged"))))
