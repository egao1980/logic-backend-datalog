(in-package #:logic-backend-datalog/spec)

;;; A model of the backend's incremental maintenance (src/backend.lisp,
;;; INCREMENTAL MAINTENANCE and "Maintenance"): DRed with stratified
;;; negation, as a DEFSPEC emitted to Quint (tests/spec/Dred.qnt).
;;;
;;; One fixed program over the constants 1..3 covers the four shapes
;;; that DRed must get right:
;;;   - transitive closure, with a cycle and a chord (path(1,3) has two
;;;     derivations, and deleting a cycle edge must not keep the cycle alive);
;;;   - mutual recursion (even / odd along edges);
;;;   - a rule pair with two derivations of one fact (ok from a or b);
;;;   - negation over lower strata (cut, lonely), and over a negated one (quiet).
;;; Two rule groups are added later (ADD-RULES), and :NEXT rules copy the
;;; edges and START and swap A with B (TICK).
;;;
;;; Facts are (relation arg1 arg2); a unary fact has arg2 = 0. In a rule,
;;; -1 -2 -3 are the variables ?x ?y ?z. Rules are grounded over the
;;; constants once (LIVE).
;;;
;;; Actions: UPDATE (assert wins over retract, as in logic-protocol),
;;; ADD-RULES, TICK. Each runs MAINTAIN, stratum by stratum, lowest first:
;;;   1. over-delete, in the old model: the retracted base facts, then every
;;;      head of an old rule with a positive premise removed (lower stratum
;;;      or over-deleted here) or a negated premise added below; never a
;;;      base fact;
;;;   2. re-derive: the over-deleted facts with a one-step derivation from
;;;      what remains;
;;;   3. insert: the asserted base facts, the heads of old rules through a
;;;      lower fact added (positive) or removed (negated), the new rules'
;;;      derivations, then semi-naive through everything added here.
;;;
;;; Invariants: the model is the least model computed from scratch; the
;;; delta is the net change; no fact survives without a derivation; a fact
;;; that lost one derivation but has another survives the over-delete.

(defspec dred (:module "Dred" :doc "DRed with stratified negation, logic-backend-datalog")
  (type fact (tuple str int int))
  (type rule (rec (head fact) (pos (set fact)) (neg (set fact)) (group int)))
  (type grule (rec (head fact) (pos (set fact)) (neg (set fact)) (group int) (stratum int)))
  (type sub (tuple int int int))
  (type out (rec (model (set fact)) (od (set fact)) (rd (set fact)) (added (set fact))))

  ;; The program. GROUP 0 is there from the start, 1 and 2 come with
  ;; ADD-RULES, -1 are the :NEXT rules.
  (pure-val rules (:returns (set rule))
    (set (rec (head (tuple "path" -1 -2)) (pos (set (tuple "edge" -1 -2))) (neg (set)) (group 0))
         (rec (head (tuple "path" -1 -3)) (pos (set (tuple "edge" -1 -2) (tuple "path" -2 -3)))
              (neg (set)) (group 0))
         (rec (head (tuple "even" -1 0)) (pos (set (tuple "start" -1 0))) (neg (set)) (group 0))
         (rec (head (tuple "odd" -2 0)) (pos (set (tuple "even" -1 0) (tuple "edge" -1 -2)))
              (neg (set)) (group 0))
         (rec (head (tuple "even" -2 0)) (pos (set (tuple "odd" -1 0) (tuple "edge" -1 -2)))
              (neg (set)) (group 0))
         (rec (head (tuple "ok" -1 0)) (pos (set (tuple "a" -1 0))) (neg (set)) (group 0))
         (rec (head (tuple "ok" -1 0)) (pos (set (tuple "b" -1 0))) (neg (set)) (group 0))
         (rec (head (tuple "cut" -1 0)) (pos (set (tuple "edge" -1 -2)))
              (neg (set (tuple "path" -2 -1))) (group 0))
         (rec (head (tuple "lonely" -1 0)) (pos (set (tuple "even" -1 0)))
              (neg (set (tuple "ok" -1 0))) (group 0))
         (rec (head (tuple "quiet" -1 0)) (pos (set (tuple "odd" -1 0)))
              (neg (set (tuple "lonely" -1 0))) (group 0))
         (rec (head (tuple "ok" -1 0)) (pos (set (tuple "odd" -1 0))) (neg (set)) (group 1))
         (rec (head (tuple "path" -1 -2)) (pos (set (tuple "path" -2 -1))) (neg (set)) (group 2))
         (rec (head (tuple "edge" -1 -2)) (pos (set (tuple "edge" -1 -2))) (neg (set)) (group -1))
         (rec (head (tuple "start" -1 0)) (pos (set (tuple "start" -1 0))) (neg (set)) (group -1))
         (rec (head (tuple "a" -1 0)) (pos (set (tuple "b" -1 0))) (neg (set)) (group -1))
         (rec (head (tuple "b" -1 0)) (pos (set (tuple "a" -1 0))) (neg (set)) (group -1))))

  (pure-val stratum-of-relation (:returns (map str int))
    (map-lit ("edge" 0) ("start" 0) ("a" 0) ("b" 0) ("path" 0) ("even" 1) ("odd" 1) ("ok" 2)
             ("cut" 3) ("lonely" 3) ("quiet" 4)))
  (pure-val constants (:returns (set int)) (set 1 2 3))
  (pure-val group-sets (:returns (set (set int))) (set (set) (set 1) (set 2) (set 1 2)))
  (pure-val universe (:returns (set fact))
    (set (tuple "edge" 1 2) (tuple "edge" 2 3) (tuple "edge" 1 3) (tuple "edge" 3 1)
         (tuple "start" 1 0) (tuple "a" 1 0) (tuple "b" 1 0) (tuple "path" 3 2)))
  (pure-val initial-base (:returns (set fact))
    (set (tuple "edge" 1 2) (tuple "edge" 2 3) (tuple "edge" 1 3) (tuple "start" 1 0) (tuple "a" 1 0)))

  ;; Grounding
  (pure-val subs (:returns (set sub))
    (fold constants (set)
          (lambda (acc x)
            (union acc (fold constants (set)
                             (lambda (acc2 y) (union acc2 (map constants (lambda (z) (tuple x y z))))))))))
  (pure-def term ((v int) (s sub)) (:returns int)
    (if (= v -1) (item s 1) (if (= v -2) (item s 2) (if (= v -3) (item s 3) v))))
  (pure-def inst ((a fact) (s sub)) (:returns fact)
    (tuple (item a 1) (term (item a 2) s) (term (item a 3) s)))
  (pure-def stratum ((f fact)) (:returns int) (get stratum-of-relation (item f 1)))
  (pure-val ground (:returns (set grule))
    (fold rules (set)
          (lambda (acc r)
            (union acc (map subs (lambda (s)
                                   (rec (head (inst (field r head) s))
                                        (pos (map (field r pos) (lambda (a) (inst a s))))
                                        (neg (map (field r neg) (lambda (a) (inst a s))))
                                        (group (field r group))
                                        (stratum (if (< (field r group) 0) -1 (stratum (field r head)))))))))))

  ;; Evaluation
  (pure-def fires ((g grule) (m (set fact))) (:returns bool)
    (and (subseteq (field g pos) m) (= (intersect (field g neg) m) (set))))
  (pure-def tp ((rs (set grule)) (m (set fact))) (:returns (set fact))
    (map (filter rs (lambda (g) (fires g m))) (lambda (g) (field g head))))
  (pure-def fix ((rs (set grule)) (m (set fact)) (k int)) (:returns (set fact))
    (fold (to 1 k) m (lambda (acc i) (union acc (tp rs acc)))))
  (pure-val possible (:returns (set fact))
    (fix (map ground (lambda (g) (with g neg (set)))) universe 16))
  (pure-val live (:returns (set grule))
    (filter ground (lambda (g) (subseteq (field g pos) possible))))
  (pure-val next-rules (:returns (set grule)) (filter live (lambda (g) (= (field g group) -1))))
  (pure-val active (:returns (map (set int) (set grule)))
    (map-by group-sets (lambda (gs) (filter live (lambda (g) (or (= (field g group) 0)
                                                                 (in (field g group) gs)))))))
  (pure-val by-stratum (:returns (map (set int) (map int (set grule))))
    (map-by group-sets (lambda (gs) (map-by (to 0 4) (lambda (s) (filter (get active gs)
                                                                         (lambda (g) (= (field g stratum) s))))))))
  (pure-def stratum-rules ((gs (set int)) (s int)) (:returns (set grule)) (get (get by-stratum gs) s))
  ;; Strata in order, each with the rounds its fixpoint needs on these
  ;; constants (MODEL-IS-CLOSED checks that they suffice).
  (pure-def least-model ((gs (set int)) (b (set fact))) (:returns (set fact))
    (fix (stratum-rules gs 4) (fix (stratum-rules gs 3) (fix (stratum-rules gs 2)
                                                             (fix (stratum-rules gs 1) (fix (stratum-rules gs 0) b 4) 6) 1) 1) 1))

  ;; DRed, one stratum
  (pure-def maintain-stratum ((acc out) (s int) (k int) (old-groups (set int)) (new-groups (set int))
                              (retracted (set fact)) (asserted (set fact)) (new-base (set fact))
                              (mold (set fact)))
      (:returns out)
    (let ((m (field acc model))
          (ps (stratum-rules new-groups s))
          (pold (stratum-rules old-groups s))
          (pnew (exclude ps pold))
          (lrem (exclude mold m))
          (ladd (exclude m mold))
          (od0 (filter retracted (lambda (f) (and (= (stratum f) s) (in f mold)))))
          (od (fold (to 1 k) od0
                    (lambda (x i)
                      (union x (filter (map (filter pold (lambda (g)
                                                           (and (fires g mold)
                                                                (or (exists (field g pos)
                                                                            (lambda (p) (or (in p lrem) (in p x))))
                                                                    (exists (field g neg) (lambda (n) (in n ladd)))))))
                                            (lambda (g) (field g head)))
                                       (lambda (f) (not (in f new-base))))))))
          (mid (exclude m od))
          (rd (filter od (lambda (f) (exists ps (lambda (g) (and (= (field g head) f) (fires g mid)))))))
          (m2 (union mid rd))
          (seeds (exclude (union (union (filter asserted (lambda (f) (= (stratum f) s)))
                                        (map (filter pold (lambda (g)
                                                            (and (fires g m2)
                                                                 (or (exists (field g pos) (lambda (p) (in p ladd)))
                                                                     (exists (field g neg) (lambda (n) (in n lrem)))))))
                                             (lambda (g) (field g head))))
                                 (tp pnew m2))
                          m2))
          (ins (fold (to 1 k) seeds
                     (lambda (x i)
                       (union x (map (filter ps (lambda (g)
                                                  (and (fires g (union m2 x))
                                                       (exists (field g pos) (lambda (p) (or (in p rd) (in p x)))))))
                                     (lambda (g) (field g head))))))))
      (rec (model (union m2 ins))
           (od (union (field acc od) od))
           (rd (union (field acc rd) rd))
           (added (union (field acc added) (union rd ins))))))

  (pure-def maintain ((old-groups (set int)) (new-groups (set int)) (old-base (set fact)) (new-base (set fact))
                      (mold (set fact)))
      (:returns out)
    (let ((r (exclude old-base new-base))
          (a (exclude new-base old-base))
          (o0 (rec (model mold) (od (set)) (rd (set)) (added (set))))
          (o1 (maintain-stratum o0 0 4 old-groups new-groups r a new-base mold))
          (o2 (maintain-stratum o1 1 6 old-groups new-groups r a new-base mold))
          (o3 (maintain-stratum o2 2 1 old-groups new-groups r a new-base mold))
          (o4 (maintain-stratum o3 3 1 old-groups new-groups r a new-base mold)))
      (maintain-stratum o4 4 1 old-groups new-groups r a new-base mold)))

  ;; State. PREV is the model before the last action; SURVIVORS-KEPT and
  ;; REDERIVED-SOME report on the last MAINTAIN (its over-deleted and
  ;; re-derived facts are not kept, so the state space stays small).
  (var base (set fact))
  (var groups (set int))
  (var model (set fact))
  (var prev (set fact))
  (var delta-added (set fact))
  (var delta-removed (set fact))
  (var survivors-kept bool)
  (var rederived-some bool)

  (action init
    (setf base initial-base
          groups (set)
          model (least-model (set) initial-base)
          prev (least-model (set) initial-base)
          delta-added (set)
          delta-removed (set)
          survivors-kept t
          rederived-some nil))

  (action update ((assert-set (set fact)) (retract-set (set fact)))
    (let ((new-base (union (exclude base (exclude retract-set assert-set)) assert-set))
          (o (maintain groups groups base new-base model)))
      (setf base new-base
            model (field o model)
            prev model
            delta-added (exclude (field o added) model)
            delta-removed (exclude (field o od) (field o model))
            survivors-kept (subseteq (intersect (field o od) (least-model groups new-base)) (field o model))
            rederived-some (/= (field o rd) (set)))))

  (action add-rules ((group int))
    (:guard (not (in group groups)))
    (let ((new-groups (union groups (set group)))
          (o (maintain groups new-groups base base model)))
      (setf groups new-groups
            model (field o model)
            prev model
            delta-added (exclude (field o added) model)
            delta-removed (exclude (field o od) (field o model))
            survivors-kept (subseteq (intersect (field o od) (least-model new-groups base)) (field o model))
            rederived-some (/= (field o rd) (set)))))

  (action tick
    (let ((new-base (tp next-rules model))
          (o (maintain groups groups base new-base model)))
      (setf base new-base
            model (field o model)
            prev model
            delta-added (exclude (field o added) model)
            delta-removed (exclude (field o od) (field o model))
            survivors-kept (subseteq (intersect (field o od) (least-model groups new-base)) (field o model))
            rederived-some (/= (field o rd) (set)))))

  (invariant model-is-least-model (= model (least-model groups base)))
  (invariant model-is-closed (subseteq (tp (get active groups) model) model))
  (invariant delta-is-net-change (and (= delta-added (exclude model prev)) (= delta-removed (exclude prev model))))
  (invariant every-fact-supported (subseteq model (union base (tp (get active groups) model))))
  (invariant second-derivation-survives survivors-kept)
  (witness some-fact-rederived rederived-some)

  (:spec-only
   ;; Batches of at most two facts in all: new facts asserted, base facts
   ;; (or the asserted ones: assert wins) retracted.
   (pure-val batches (:returns (set (set fact)))
     (union (set (set))
            (fold universe (set) (lambda (acc f) (union acc (map universe (lambda (g) (set f g))))))))
   (action step
     (any (nondet (assert-set (one-of (filter batches (lambda (b) (= (intersect b base) (set))))))
            (nondet (retract-set (one-of (filter batches (lambda (r)
                                                            (and (<= (+ (size r) (size assert-set)) 2)
                                                                 (subseteq r (union base assert-set)))))))
              (update assert-set retract-set)))
          (nondet (group (one-of (set 1 2)))
            (add-rules group))
          (tick)))))
