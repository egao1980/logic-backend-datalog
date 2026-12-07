module Dred {
  type Fact = (str, int, int)
  type Rule = { head: Fact, pos: Set[Fact], neg: Set[Fact], group: int }
  type Grule = { head: Fact, pos: Set[Fact], neg: Set[Fact], group: int, stratum: int }
  type Sub = (int, int, int)
  type Out = { model: Set[Fact], od: Set[Fact], rd: Set[Fact], added: Set[Fact] }
  pure val rules: Set[Rule] = Set({ head: ("path", -1, -2), pos: Set(("edge", -1, -2)), neg: Set(), group: 0 }, { head: ("path", -1, -3), pos: Set(("edge", -1, -2), ("path", -2, -3)), neg: Set(), group: 0 }, { head: ("even", -1, 0), pos: Set(("start", -1, 0)), neg: Set(), group: 0 }, { head: ("odd", -2, 0), pos: Set(("even", -1, 0), ("edge", -1, -2)), neg: Set(), group: 0 }, { head: ("even", -2, 0), pos: Set(("odd", -1, 0), ("edge", -1, -2)), neg: Set(), group: 0 }, { head: ("ok", -1, 0), pos: Set(("a", -1, 0)), neg: Set(), group: 0 }, { head: ("ok", -1, 0), pos: Set(("b", -1, 0)), neg: Set(), group: 0 }, { head: ("cut", -1, 0), pos: Set(("edge", -1, -2)), neg: Set(("path", -2, -1)), group: 0 }, { head: ("lonely", -1, 0), pos: Set(("even", -1, 0)), neg: Set(("ok", -1, 0)), group: 0 }, { head: ("quiet", -1, 0), pos: Set(("odd", -1, 0)), neg: Set(("lonely", -1, 0)), group: 0 }, { head: ("ok", -1, 0), pos: Set(("odd", -1, 0)), neg: Set(), group: 1 }, { head: ("path", -1, -2), pos: Set(("path", -2, -1)), neg: Set(), group: 2 }, { head: ("edge", -1, -2), pos: Set(("edge", -1, -2)), neg: Set(), group: -1 }, { head: ("start", -1, 0), pos: Set(("start", -1, 0)), neg: Set(), group: -1 }, { head: ("a", -1, 0), pos: Set(("b", -1, 0)), neg: Set(), group: -1 }, { head: ("b", -1, 0), pos: Set(("a", -1, 0)), neg: Set(), group: -1 })
  pure val stratumOfRelation: (str -> int) = Map("edge" -> 0, "start" -> 0, "a" -> 0, "b" -> 0, "path" -> 0, "even" -> 1, "odd" -> 1, "ok" -> 2, "cut" -> 3, "lonely" -> 3, "quiet" -> 4)
  pure val constants: Set[int] = Set(1, 2, 3)
  pure val groupSets: Set[Set[int]] = Set(Set(), Set(1), Set(2), Set(1, 2))
  pure val universe: Set[Fact] = Set(("edge", 1, 2), ("edge", 2, 3), ("edge", 1, 3), ("edge", 3, 1), ("start", 1, 0), ("a", 1, 0), ("b", 1, 0), ("path", 3, 2))
  pure val initialBase: Set[Fact] = Set(("edge", 1, 2), ("edge", 2, 3), ("edge", 1, 3), ("start", 1, 0), ("a", 1, 0))
  pure val subs: Set[Sub] = constants.fold(Set(), ((acc, x) => acc.union(constants.fold(Set(), ((acc2, y) => acc2.union(constants.map((z => (x, y, z)))))))))
  pure def term(v: int, s: Sub): int = (if ((v == -1)) s._1 else (if ((v == -2)) s._2 else (if ((v == -3)) s._3 else v)))
  pure def inst(a: Fact, s: Sub): Fact = (a._1, term(a._2, s), term(a._3, s))
  pure def stratum(f: Fact): int = stratumOfRelation.get(f._1)
  pure val ground: Set[Grule] = rules.fold(Set(), ((acc, r) => acc.union(subs.map((s => { head: inst(r.head, s), pos: r.pos.map((a => inst(a, s))), neg: r.neg.map((a => inst(a, s))), group: r.group, stratum: (if ((r.group < 0)) -1 else stratum(r.head)) })))))
  pure def fires(g: Grule, m: Set[Fact]): bool = (g.pos.subseteq(m) and (g.neg.intersect(m) == Set()))
  pure def tp(rs: Set[Grule], m: Set[Fact]): Set[Fact] = rs.filter((g => fires(g, m))).map((g => g.head))
  pure def fix(rs: Set[Grule], m: Set[Fact], k: int): Set[Fact] = 1.to(k).fold(m, ((acc, i) => acc.union(tp(rs, acc))))
  pure val possible: Set[Fact] = fix(ground.map((g => g.with("neg", Set()))), universe, 16)
  pure val live: Set[Grule] = ground.filter((g => g.pos.subseteq(possible)))
  pure val nextRules: Set[Grule] = live.filter((g => (g.group == -1)))
  pure val active: (Set[int] -> Set[Grule]) = groupSets.mapBy((gs => live.filter((g => ((g.group == 0) or g.group.in(gs))))))
  pure val byStratum: (Set[int] -> (int -> Set[Grule])) = groupSets.mapBy((gs => 0.to(4).mapBy((s => active.get(gs).filter((g => (g.stratum == s)))))))
  pure def stratumRules(gs: Set[int], s: int): Set[Grule] = byStratum.get(gs).get(s)
  pure def leastModel(gs: Set[int], b: Set[Fact]): Set[Fact] = fix(stratumRules(gs, 4), fix(stratumRules(gs, 3), fix(stratumRules(gs, 2), fix(stratumRules(gs, 1), fix(stratumRules(gs, 0), b, 4), 6), 1), 1), 1)
  pure def maintainStratum(acc: Out, s: int, k: int, oldGroups: Set[int], newGroups: Set[int], retracted: Set[Fact], asserted: Set[Fact], newBase: Set[Fact], mold: Set[Fact]): Out = {
    val m = acc.model
    val ps = stratumRules(newGroups, s)
    val pold = stratumRules(oldGroups, s)
    val pnew = ps.exclude(pold)
    val lrem = mold.exclude(m)
    val ladd = m.exclude(mold)
    val od0 = retracted.filter((f => ((stratum(f) == s) and f.in(mold))))
    val od = 1.to(k).fold(od0, ((x, i) => x.union(pold.filter((g => (fires(g, mold) and (g.pos.exists((p => (p.in(lrem) or p.in(x)))) or g.neg.exists((n => n.in(ladd))))))).map((g => g.head)).filter((f => not(f.in(newBase)))))))
    val mid = m.exclude(od)
    val rd = od.filter((f => ps.exists((g => ((g.head == f) and fires(g, mid))))))
    val m2 = mid.union(rd)
    val seeds = asserted.filter((f => (stratum(f) == s))).union(pold.filter((g => (fires(g, m2) and (g.pos.exists((p => p.in(ladd))) or g.neg.exists((n => n.in(lrem))))))).map((g => g.head))).union(tp(pnew, m2)).exclude(m2)
    val ins = 1.to(k).fold(seeds, ((x, i) => x.union(ps.filter((g => (fires(g, m2.union(x)) and g.pos.exists((p => (p.in(rd) or p.in(x))))))).map((g => g.head)))))
    { model: m2.union(ins), od: acc.od.union(od), rd: acc.rd.union(rd), added: acc.added.union(rd.union(ins)) }
  }
  pure def maintain(oldGroups: Set[int], newGroups: Set[int], oldBase: Set[Fact], newBase: Set[Fact], mold: Set[Fact]): Out = {
    val r = oldBase.exclude(newBase)
    val a = newBase.exclude(oldBase)
    val o0 = { model: mold, od: Set(), rd: Set(), added: Set() }
    val o1 = maintainStratum(o0, 0, 4, oldGroups, newGroups, r, a, newBase, mold)
    val o2 = maintainStratum(o1, 1, 6, oldGroups, newGroups, r, a, newBase, mold)
    val o3 = maintainStratum(o2, 2, 1, oldGroups, newGroups, r, a, newBase, mold)
    val o4 = maintainStratum(o3, 3, 1, oldGroups, newGroups, r, a, newBase, mold)
    maintainStratum(o4, 4, 1, oldGroups, newGroups, r, a, newBase, mold)
  }
  var base: Set[Fact]
  var groups: Set[int]
  var model: Set[Fact]
  var prev: Set[Fact]
  var deltaAdded: Set[Fact]
  var deltaRemoved: Set[Fact]
  var survivorsKept: bool
  var rederivedSome: bool
  action init = all {
    base' = initialBase,
    groups' = Set(),
    model' = leastModel(Set(), initialBase),
    prev' = leastModel(Set(), initialBase),
    deltaAdded' = Set(),
    deltaRemoved' = Set(),
    survivorsKept' = true,
    rederivedSome' = false,
  }
  action update(assertSet: Set[Fact], retractSet: Set[Fact]): bool = all {
    {
      val newBase = base.exclude(retractSet.exclude(assertSet)).union(assertSet)
      val o = maintain(groups, groups, base, newBase, model)
      all {
        base' = newBase,
        model' = o.model,
        prev' = model,
        deltaAdded' = o.added.exclude(model),
        deltaRemoved' = o.od.exclude(o.model),
        survivorsKept' = o.od.intersect(leastModel(groups, newBase)).subseteq(o.model),
        rederivedSome' = (o.rd != Set()),
      }
    },
    groups' = groups,
  }
  action addRules(group: int): bool = all {
    not(group.in(groups)),
    {
      val newGroups = groups.union(Set(group))
      val o = maintain(groups, newGroups, base, base, model)
      all {
        groups' = newGroups,
        model' = o.model,
        prev' = model,
        deltaAdded' = o.added.exclude(model),
        deltaRemoved' = o.od.exclude(o.model),
        survivorsKept' = o.od.intersect(leastModel(newGroups, base)).subseteq(o.model),
        rederivedSome' = (o.rd != Set()),
      }
    },
    base' = base,
  }
  action tick = all {
    {
      val newBase = tp(nextRules, model)
      val o = maintain(groups, groups, base, newBase, model)
      all {
        base' = newBase,
        model' = o.model,
        prev' = model,
        deltaAdded' = o.added.exclude(model),
        deltaRemoved' = o.od.exclude(o.model),
        survivorsKept' = o.od.intersect(leastModel(groups, newBase)).subseteq(o.model),
        rederivedSome' = (o.rd != Set()),
      }
    },
    groups' = groups,
  }
  val modelIsLeastModel = (model == leastModel(groups, base))
  val modelIsClosed = tp(active.get(groups), model).subseteq(model)
  val deltaIsNetChange = ((deltaAdded == model.exclude(prev)) and (deltaRemoved == prev.exclude(model)))
  val everyFactSupported = model.subseteq(base.union(tp(active.get(groups), model)))
  val secondDerivationSurvives = survivorsKept
  val someFactRederived = rederivedSome
  pure val batches: Set[Set[Fact]] = Set(Set()).union(universe.fold(Set(), ((acc, f) => acc.union(universe.map((g => Set(f, g)))))))
  action step = any {
    {
      nondet assertSet = batches.filter((b => (b.intersect(base) == Set()))).oneOf()
      nondet retractSet = batches.filter((r => (((r.size() + assertSet.size()) <= 2) and r.subseteq(base.union(assertSet))))).oneOf()
      update(assertSet, retractSet)
    },
    {
      nondet group = Set(1, 2).oneOf()
      addRules(group)
    },
    tick,
  }
}
