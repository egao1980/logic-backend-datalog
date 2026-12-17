# logic-backend-datalog

The default backend for [logic-protocol](https://github.com/egao1980/logic-protocol), slice L0 of Track L. Pure Lisp, no dependencies besides the protocol:

- semi-naive bottom-up evaluation, stratum by stratum;
- incremental maintenance: semi-naive for additions, DRed (delete and re-derive) for retractions, across strata with stratified negation; an update costs about what it changes;
- optional Dedalus-style time-step rules (`(rule (next …) :- …)`, `tick`);
- stratified aggregates (`(aggregate :min|:max|:sum|:count …)`, logic-protocol 0.7);
- proofs and why-not traces as the protocol defines them.

Loading it sets `logic-protocol:*logic-backend*` when unset.

0.8.1 bounds outside rules and facts (2026-12-17 review). `glob` matches greedily and backtracks to the last `*` only, so a pattern with many stars against a long string costs at most pattern × string steps, no longer one per way to split the string (#23). A join that derives nothing is charged too: every fact a join looks at counts, one budget step per 64, so the step limit and `:seconds` stop a body whose last filter always fails (#24). Callers see more steps on large joins; `logic-budget-exceeded` and its `continue` restart are unchanged.

0.8.0 runs logic-protocol 0.8.0 and makes many small models built from one rule set cheap (#20, logic-protocol#21):

- an update that only asserts, into a program whose model is small next to it (a rules-only program, an empty one, a `copy-program` of one, a `query … :assume` over one), rebuilds the reached relations from scratch with no incremental bookkeeping (P7 in the header of `src/backend.lisp`). Same model, same delta;
- an argument position is indexed on its first lookup, and an index bucket is a list until it grows past 16 facts (it was one hash table per value);
- `backend-copy-state` for `copy-program`: the copy shares the compiled rules.

One calendar year model (43 rules from cl-stack-calendars with negation and aggregates, 1162 facts; `bench-year-models`), ms per model on SBCL 2.6.11 arm64:

| | 0.7.0 | 0.8.0 |
|---|---|---|
| `make-program :rules … :facts …` | 3.39 | 0.77 |
| `query … :assume facts` on a rules-only program | 2.02 | 0.46 |
| `update :assert facts` on a rules-only program | 3.70 | 0.59 |
| `copy-program rules-only :facts facts` | — | 0.49 |

```lisp
;; One rule set, many fact sets (*YEAR-RULES* and YEAR-FACTS are in
;; tests/year-model-test.lisp): build it once, copy it per fact set.
(defvar *rules-only* (make-program :rules *year-rules*))
(let ((year (copy-program *rules-only* :facts (year-facts 2024))))
  (query year '(day-status ?d ?n))
  (explain year '(substitute :workday 2024055 2024053 "День защитника Отечества")))
;; Or, for one read, nothing kept:
(query *rules-only* '(day-status ?d ?n) :assume (year-facts 2024))
```

0.7.0 runs logic-protocol 0.7.0 and evaluates stratified aggregates (logic-protocol#7). "The first free day after D" is one rule:

```lisp
(rule (substitute ?h ?t) :- (arrive ?h)
      (aggregate :min ?t ?d (free ?d) (> ?d ?h)))
```

An aggregate runs as a filter once its group is bound; maintenance redoes a rule when a relation read inside one of its aggregates changes. EXPLAIN shows it as one `aggregate-step` with its witnesses, so a proof no longer walks the days. One calendar year (427 days, 1057 facts, first-in-first-out substitutes for competing holidays over a year end): 1.9 ms to build on SBCL against 5.5 ms for the queue walk the calendars prototype used (`succ` counters, a `next-day` chain), and proof height 9 against 805 (`bench-calendar-first-free-day`). Random programs in the `:auto` / `:reference` equivalence tests now include aggregates.

0.6.0 runs logic-protocol 0.6.0 (real numbers, logic-protocol#18): `<`, `<=`, `>`, `>=` compare any two rationals, integers and ratios mixed, so a threshold such as `(>= ?p 9/10)` or one written as a float (`0.9d0`, read exactly as a rational by the protocol) works. The conformance suite adds `real-test`.

0.5.0 makes the DRed trace replay public (#16): `logic-backend-datalog/replay` exports `dred-driver` (an MBT driver whose SUT is a program of this backend), `dred-trace-files` / `read-dred-traces` (the 12 frozen traces), `broken-trace-file` / `read-broken-trace` (the no-re-derive trace, which diverges at state 5), `replay-dred-trace` and `replay-dred-traces` (`:strategy :auto | :reference`, `:regime :default | :always | :never`; a divergence signals `spec-conformance-divergence`). The join-order benchmark compares medians of 7 runs on both sides (#15).

```lisp
(asdf:load-system "logic-backend-datalog/replay")
(logic-backend-datalog/replay:replay-dred-traces :strategy :reference) ; => 12
```

0.4.3 adds a formal model of the incremental maintenance (#10, verification epic egao1980/cl-stack#615). `tests/spec/dred.lisp` is a spec-protocol `defspec` of DRed with stratified negation: one program over the constants 1..3 with transitive closure (a cycle and a chord), mutual recursion, a fact with two derivations, negation over lower strata, two rule groups added later and `:next` rules. Actions `update`, `add-rules`, `tick`, each run as over-delete, re-derive, insert, stratum by stratum. Invariants: the model is the least model computed from scratch, the delta is the net change, every fact has a derivation, a fact that loses one derivation but keeps another survives. `tests/spec/Dred.qnt` is the emitted Quint. The test-op replays 12 frozen `quint run --mbt` traces (240 steps) on this backend under `:reference` and under `:auto` in every threshold regime, checks that a trace of a broken model (no re-derive) diverges, and simulates and replays fresh traces when quint is installed. No code change.

Model checking runs locally (JDK 17+). TLC explores every reachable state of the bounded model: 36,124 distinct states, 1.56M transitions, no invariant violated (quint 0.33, 4 workers, 13.5 min):

```sh
quint verify tests/spec/Dred.qnt --backend tlc \
  --invariants modelIsLeastModel modelIsClosed deltaIsNetChange everyFactSupported secondDerivationSurvives
```

Apalache (`quint verify` without `--backend tlc`) runs out of a 6 GB heap even at `--max-steps 1`: the symbolic encoding of the grounded fixpoints is too large. TLC covers the bounded model in full instead.

0.4.2 runs the conformance suite of logic-protocol 0.5.0: every test that builds a program ends with `check-model`, an independent model, proof and why-not checker (logic-protocol#13). No code change.

0.4.1 fixes concurrent reads (#11): compiled join plans kept per rule shared their lookup keys between threads, so a negated literal could be checked against another thread's fact (`:assume` answers through `not` were sometimes the unassumed model). Each plan run now fills its own keys. Needs logic-protocol 0.4.1 (its conformance suite gains the concurrent `:assume` + `not` test).

Since 0.4.0 it needs logic-protocol 0.4.0 (one stratification per `add-rules` call, `explain :depth`, `proof-rules`; proofs here share subproofs, so the summaries are linear) and names `:weak-constraints` as unsupported (`weak-instances` still grounds weak rules on it).

Since 0.3.0 a query with `:assume` reads a copy-on-write overlay (`backend-assume`): only the relations the assumed facts reach are copied, and the program's state is never written. Reads write no shared state (rules compile when added, EXPLAIN caches are published whole), so many threads can query one program at once while nobody writes it.

Since 0.2.0 the default evaluator compiles each rule once (numbered variables, vector environments, precomputed join plans), orders joins by the size of what each atom reads, maintains a stratum set-at-a-time when a change is large compared with the relations it touches, indexes the old view that deletions read, and computes EXPLAIN heights semi-naively over the explained relation's dependencies only. So loading facts into a program that already has its rules costs about what adding the rules afterwards costs, and a bulk retraction about what the matching assertion costs. The 0.1.0 evaluator stays available internally as the oracle that the new one is tested against; the API does not change.

Tests: the test-op runs logic-protocol's own tests, logic-protocol's backend conformance suite on this backend, and this repo's Datalog-specific tests: incremental cost, equivalence of the two evaluators on random programs (model, deltas, proofs), and benchmarks with generous ratio bounds.

Design: [cl-stack/docs/capabilities/logic.md](https://github.com/egao1980/cl-stack/blob/main/docs/capabilities/logic.md). Normative notes: the header of `src/backend.lisp`.

## License

MIT — see [LICENSE](LICENSE).
