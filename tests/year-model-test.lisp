(in-package #:logic-backend-datalog/tests)

;;; logic-backend-datalog#20, logic-protocol#21: many small models built
;;; from one rule set. The shape of a cl-stack-calendars year model (0.53.0,
;;; docs/LOGIC-MIGRATION.md §5): ~40 rules with stratified negation and
;;; aggregates, ~1100 base facts per year, a few relations read back.
;;;
;;; The rules are copied from cl-stack-calendars src/logic/rules.lisp
;;; (origin/main, 0.53.0): modules :CORE-PRECEDENCE, :NOMINAL-OBSERVANCE,
;;; :SUBSTITUTE-QUEUE (QUEUE-FORMS expanded), :RU-TK-112-TRANSFER and
;;; :US-FEDERAL-IN-LIEU, :BUSINESS-DAY, :PREVIOUS-WEEKDAY and
;;; :BACKWARD-SUBSTITUTE. The facts are a synthetic year in the shape of its
;;; CALENDAR-YEAR-FACTS (a 427-day window, Dec 1 to Jan 31 next).

(defparameter *year-rules*
  '(;; :core-precedence
    (rule (nominal-live ?d ?n ?p) :- (nominal ?d ?n ?p) (not (suppressed ?d)))
    (rule (occupied ?d) :- (nominal-live ?d ?n ?p))
    (rule (occupied ?d) :- (transfer-to ?d ?n) (not (suppressed ?d)))
    (rule (rest-dow ?d) :- (weekend-dow ?d) (not (working-override ?d)))
    (rule (pre-holiday ?d ?n) :- (observed ?d ?n) (not (suppressed ?d)))
    (rule (holiday ?d ?n) :- (pre-holiday ?d ?n))
    (rule (holiday ?d ?n) :- (pass-observed ?d ?n) (not (suppressed ?d)))
    (rule (rule-named ?d) :- (pre-holiday ?d ?n))
    (rule (rule-named ?d) :- (pass-observed ?d ?n) (not (suppressed ?d)))
    (rule (holiday ?d ?n) :- (transfer-to ?d ?n) (not (suppressed ?d)) (not (rule-named ?d)))
    (rule (holiday-day ?d) :- (holiday ?d ?n))
    (rule (day-status ?d ?n) :- (holiday ?d ?n))
    (rule (day-status ?d 0) :- (day ?d) (not (rest-dow ?d)) (not (holiday-day ?d)))
    ;; :nominal-observance
    (rule (observed ?d ?n) :- (nominal-live ?d ?n :none))
    ;; :substitute-queue, (:queue arrive free sub) expanded
    (rule (sub-used ?q) :- (arrive ?q ?h ?k))
    (rule (sub-day ?q ?h) :- (arrive ?q ?h ?k))
    (rule (sub-prev ?q ?h ?k ?h ?j) :-
          (arrive ?q ?h ?k) (aggregate :max ?j ?k1 (arrive ?q ?h ?k1) (< ?k1 ?k)))
    (rule (sub-before ?q ?h ?p) :-
          (sub-day ?q ?h) (aggregate :max ?p ?h1 (sub-day ?q ?h1) (< ?h1 ?h)))
    (rule (sub-last ?q ?h ?j) :- (sub-day ?q ?h) (aggregate :max ?j ?k2 (arrive ?q ?h ?k2)))
    (rule (sub-prev ?q ?h ?k ?p ?j) :-
          (arrive ?q ?h ?k) (aggregate :count 0 (arrive ?q ?h ?k3) (< ?k3 ?k))
          (sub-before ?q ?h ?p) (sub-last ?q ?p ?j))
    (rule (sub-has-prev ?q ?h ?k) :- (sub-prev ?q ?h ?k ?p ?j))
    (rule (sub ?q ?h ?k ?t) :-
          (arrive ?q ?h ?k) (not (sub-has-prev ?q ?h ?k))
          (aggregate :min ?t ?d (free ?q ?d) (> ?d ?h)))
    (rule (sub ?q ?h ?k ?t) :-
          (sub-prev ?q ?h ?k ?p ?j) (sub ?q ?p ?j ?u)
          (aggregate :min ?t ?d2 (free ?q ?d2) (> ?d2 ?h) (> ?d2 ?u)))
    (rule (free :weekday ?d) :- (sub-used :weekday) (day ?d) (not (weekend-dow ?d)) (not (occupied ?d)))
    (rule (free :workday ?d) :- (sub-used :workday) (day ?d) (not (rest-dow ?d)) (not (occupied ?d)))
    (rule (substitute ?q ?t ?h ?n) :- (sub ?q ?h ?n ?t))
    (rule (observed ?t ?l) :- (sub ?q ?h ?n ?t) (sub-label ?n ?l) (not (sub-cancelled ?q ?t ?h)))
    ;; :ru-tk-112-transfer
    (rule (observed ?d ?n) :- (nominal-live ?d ?n :ru-tk-112-transfer))
    (rule (ru-new-year-block ?d) :- (nominal-live ?d ?n :ru-tk-112-transfer)
          (ymd ?d ?y 1 ?dom) (<= ?dom 8) (>= ?y 2013))
    (rule (arrive :workday ?d ?n) :-
          (nominal-live ?d ?n :ru-tk-112-transfer) (weekend-dow ?d)
          (not (ru-new-year-block ?d)))
    (rule (sub-cancelled :workday ?t ?h) :-
          (sub :workday ?h ?n ?t) (nominal-live ?h ?n :ru-tk-112-transfer) (transfer-from ?h))
    (rule (sub-cancelled :workday ?t ?h) :-
          (sub :workday ?h ?n ?t) (nominal-live ?h ?n :ru-tk-112-transfer) (transfer-from ?t))
    ;; :us-federal-in-lieu
    (rule (in-lieu ?d ?n ?d) :- (nominal-live ?d ?n :us-federal-in-lieu) (not (weekend-dow ?d)))
    (rule (in-lieu ?f ?n ?d) :- (nominal-live ?d ?n :us-federal-in-lieu) (weekday ?d 6) (next-day ?f ?d))
    (rule (in-lieu ?m ?n ?d) :- (nominal-live ?d ?n :us-federal-in-lieu) (weekday ?d 7) (next-day ?d ?m))
    (rule (observed ?d ?n) :- (in-lieu ?d ?n ?d))
    (rule (observed ?t ?l) :- (in-lieu ?t ?n ?d) (/= ?t ?d) (sub-label ?n ?l))
    (rule (in-lieu-collision ?t ?n ?m) :- (in-lieu ?t ?n ?d) (nominal-live ?t ?m ?p) (/= ?n ?m))
    ;; :business-day
    (rule (business-day ?d) :- (day-status ?d 0))
    ;; :previous-weekday
    (rule (observed ?d ?n) :- (nominal-live ?d ?n :previous-weekday) (not (weekend-dow ?d)))
    (rule (back-arrive ?d ?n) :- (nominal-live ?d ?n :previous-weekday) (weekend-dow ?d))
    ;; :backward-substitute
    (rule (observed ?t ?l) :- (back-arrive ?h ?n)
          (aggregate :max ?t ?d (back-free ?d) (< ?d ?h)) (sub-label ?n ?l))
    (rule (back-free ?d) :- (day ?d) (not (weekend-dow ?d)) (not (occupied ?d))))
  "43 rules of a calendar year model (see the header for their source).")

(defun year-facts (year)
  "Base facts of a synthetic YEAR (an integer), ~1100 of them: a 427-day
window of (day D) from Dec 1 of YEAR-1, (weekday D 6|7), (weekend-dow D),
(next-day D D+1), (window-start D), nominal dates under three policies
with their (ymd …) and (sub-label …), decree transfers and a working
Saturday. Dates are day numbers, YEAR's Jan 1 being (* YEAR 1000)."
  (let* ((jan1 (* year 1000))
         (lo (- jan1 31))
         (hi (+ jan1 365 30))
         (dow0 (1+ (mod year 7)))          ; weekday of Jan 1, 1 = Monday
         (facts '()))
    (flet ((dow (d) (1+ (mod (+ (- dow0 1) (- d jan1)) 7)))
           (add (f) (push f facts)))
      (loop for d from lo to hi
            for w = (dow d)
            do (add (list 'day d))
               (when (member w '(6 7))
                 (add (list 'weekend-dow d))
                 (add (list 'weekday d w)))
               (when (< d hi) (add (list 'next-day d (1+ d)))))
      (add (list 'window-start lo))
      ;; Nominal dates: offsets in YEAR (and the next January), name, policy.
      (let ((nominals
              (append
               (loop for y in (list year (1+ year))
                     nconc (loop for k from 0 below 8
                                 collect (list (+ (* y 1000) k) (format nil "Новый год ~D" (1+ k))
                                               :ru-tk-112-transfer)))
               (list (list (+ jan1 6) "Рождество" :ru-tk-112-transfer)
                     (list (+ jan1 53) "День защитника Отечества" :ru-tk-112-transfer)
                     (list (+ jan1 66) "Международный женский день" :ru-tk-112-transfer)
                     (list (+ jan1 120) "Праздник Весны и Труда" :ru-tk-112-transfer)
                     (list (+ jan1 128) "День Победы" :ru-tk-112-transfer)
                     (list (+ jan1 162) "День России" :ru-tk-112-transfer)
                     (list (+ jan1 307) "День народного единства" :ru-tk-112-transfer)
                     (list (+ jan1 184) "Independence Day" :us-federal-in-lieu)
                     (list (+ jan1 358) "Christmas Day" :us-federal-in-lieu)
                     (list (+ jan1 14) "Founders Day" :none)
                     (list (+ jan1 250) "Harvest Day" :none)
                     (list (+ jan1 216) "Summer Day" :previous-weekday)))))
        (dolist (n nominals)
          (destructuring-bind (d name policy) n
            (when (<= lo d hi)
              (add (list 'nominal d name policy))
              (add (list 'ymd d (floor d 1000) (if (< (mod d 1000) 31) 1 2) (1+ (mod d 1000)))))))
        (dolist (name (remove-duplicates (mapcar #'second nominals) :test #'string=))
          (add (list 'sub-label name (format nil "Перенос: ~A" name)))))
      ;; Decrees: two transfers (one moving a holiday away), a working Saturday.
      (add (list 'transfer-to (+ jan1 121) "перенос выходного"))
      (add (list 'transfer-to (+ jan1 363) "перенос выходного"))
      (add (list 'transfer-from (+ jan1 53)))
      (add (list 'working-override (+ jan1 (- 6 (mod (- dow0 1) 7)) 280)))
      facts)))

(defun year-status (program facts)
  "The year's (day-status ?d ?n) answers with FACTS assumed on PROGRAM."
  (query program '(day-status ?d ?n) :assume facts :budget :unlimited))

(defun per-model (runs thunk)
  "Seconds per call of THUNK: the best of seven batches of RUNS calls."
  (/ (best-seconds 7 (lambda () (dotimes (i runs) (funcall thunk)))) runs))

(deftest bench-year-models
  ;; Four ways to get a year model from one rule set: a new program with
  ;; rules and facts, :ASSUME on a rules-only program, UPDATE of a
  ;; rules-only program with the year's facts (a 1100-fact delta), and
  ;; COPY-PROGRAM of the rules-only program with the facts.
  (let* ((facts (year-facts 2024))
         (rules-only (make-program :rules *year-rules* :budget :unlimited))
         (full (make-program :rules *year-rules* :facts facts :budget :unlimited))
         (expected (query full '(day-status ?d ?n) :budget :unlimited))
         (runs 100))
    (ok (= 43 (length *year-rules*)) "43 rules")
    (ok (< 1000 (length facts) 1200) (format nil "~D facts" (length facts)))
    (ok (equal expected (year-status rules-only facts)) ":assume = a program with the facts")
    (ok (equal expected (with-strategy (:reference)
                          (query (make-program :rules *year-rules* :facts facts :budget :unlimited)
                                 '(day-status ?d ?n) :budget :unlimited)))
        ":auto = :reference")
    (ok (member '(substitute :workday 2024055 2024053 "День защитника Отечества")
                (program-facts full :relation 'substitute) :test #'equal)
        "a substitute day was placed")
    (ok (equal expected (query (copy-program rules-only :facts facts :budget :unlimited)
                               '(day-status ?d ?n) :budget :unlimited))
        "copy-program = a program with the facts")
    (let ((build (per-model runs (lambda () (make-program :rules *year-rules* :facts facts
                                                                  :budget :unlimited))))
          (copy (per-model runs (lambda () (copy-program rules-only :facts facts :budget :unlimited))))
          (assume (per-model runs (lambda () (year-status rules-only facts))))
          (update (/ (loop repeat 7
                           minimize (let ((ps (loop repeat runs
                                                    collect (make-program :rules *year-rules*
                                                                          :budget :unlimited))))
                                      (seconds (lambda ()
                                                 (dolist (p ps)
                                                   (update p :assert facts :budget :unlimited))))))
                     runs)))
      (format t "~&  [bench] year model, ~D rules x ~D facts, ms per model: make-program ~,3F, ~
:assume query ~,3F, update ~,3F, copy-program ~,3F~%"
              (length *year-rules*) (length facts)
              (* 1000 build) (* 1000 assume) (* 1000 update) (* 1000 copy))
      (ok (plusp (+ build assume update copy))))))
