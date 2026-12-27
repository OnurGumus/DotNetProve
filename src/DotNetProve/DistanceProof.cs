using System.Collections.Immutable;
using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    void ProveDistances(MethodRef method, int maxRows, int maxColumns, DistancePlan plan)
    {
        var state = new State { Path = Cond.True, Stack = [], Mem = ImmutableDictionary<int, string>.Empty };
        void Check(Cond path, Cond property, string why, int pc) =>
            Oblige(state.Fork(pc, path), property, "graph induction: " + why, method, pc);
        Val Word(int n) => Smt.Const(unchecked((uint)n), 32);
        Val Fresh(string name) => _s.Fresh(name, 32);
        Cond Eq(Val a, Val b) => _s.Compare("=", a, b);
        Cond Lt(Val a, Val b) => _s.Compare("bvslt", a, b);
        Cond Le(Val a, Val b) => _s.Compare("bvsle", a, b);
        Cond And(Cond a, Cond b) => _s.And(a, b);
        Cond Or(Cond a, Cond b) => _s.Or(a, b);
        Cond Not(Cond p) => _s.Not(p);
        Val Plus(Val a, Val b) => _s.Binary("bvadd", a, b);
        Val Minus(Val a, Val b) => _s.Binary("bvsub", a, b);
        var zero = Word(0);
        var one = Word(1);
        var cap = Word(maxRows * maxColumns);
        var rows = Fresh("rows");
        var cols = Fresh("columns");
        var shape = And(And(Lt(zero, rows), Le(rows, Word(maxRows))),
                        And(Lt(zero, cols), Le(cols, Word(maxColumns))));
        // There is always an open singleton maze or an empty source grid.
        _bodyPaths.Add(shape);
        CheckFrontier(Check, plan.Drain);
        CheckWorklist(cap, Check, plan.Drain);

        // The selected graph is the open cells, or the union of sources
        // and targets. In the latter case a source is logically marked by
        // its value 2 from the start. Each discovered target becomes 2.
        // All distance-zero vertices are seeded before the first removal.
        // At a layer d all vertices of true distance <= d are discovered;
        // the FIFO contains only d followed by d+1. The true distance of
        // a new neighbour is > d by that invariant, and <= d+1 by the edge.
        var d = Fresh("layer");
        var tail = Fresh("tail");
        var distance = Fresh("shortest");
        var layer = And(Le(zero, d), Lt(d, cap));
        var arrival = Plus(d, Word(plan.Increment));
        var fresh = And(layer, And(Lt(d, distance), And(Le(distance, Plus(d, one)), Lt(distance, cap))));
        var queued = And(Le(d, tail), Le(tail, Plus(d, one)));
        Check(fresh, Eq(arrival, distance), "discovery is not at shortest distance", plan.Arrival);
        Check(And(fresh, queued), And(Le(tail, arrival), Le(arrival, Plus(d, one))),
            "enqueue violates FIFO layer order", plan.Arrival);

        // At the layer boundary every marked vertex at distance d has
        // been popped. Every vertex at distance d+1 has a predecessor of
        // distance d on a shortest path. The complete direction scan makes
        // every processed vertex closed under edges.
        Cond marked = _s.NonZero(_s.Fresh("marked_predecessor", 1));
        Cond pending = _s.NonZero(_s.Fresh("pending_predecessor", 1));
        Cond reached = _s.NonZero(_s.Fresh("marked_successor", 1));
        Cond closed = Or(Or(Not(marked), pending), reached);
        var predecessor = Fresh("predecessor");
        var shortestEdge = And(Eq(distance, Plus(d, one)), Eq(predecessor, Minus(distance, one)));
        var oldLayer = And(Or(Lt(d, predecessor), marked), Or(Not(Eq(predecessor, d)), Not(pending)));
        Check(And(layer, And(shortestEdge, And(oldLayer, closed))), reached,
            "incomplete next layer", plan.Drain);

        if (plan.Boundary is { } accept)
        {
            var r = Fresh("row");
            var c = Fresh("column");
            var cell = And(shape, And(And(Le(zero, r), Lt(r, rows)), And(Le(zero, c), Lt(c, cols))));
            var boundary = Or(Or(Eq(r, zero), Eq(Plus(r, one), rows)),
                              Or(Eq(c, zero), Eq(Plus(c, one), cols)));
            var exit = And(Not(Eq(d, zero)), boundary);
            CheckAcceptance(accept, [r, c, rows, cols, d], And(cell, layer), exit, Check);

            // -1 denotes no qualifying removal. Otherwise the first match
            // is already <= the current distance and cannot be improved.
            var best = Fresh("first_exit");
            var none = Eq(best, Word(-1));
            var history = Or(none, And(Le(zero, best), Le(best, d)));
            var next = _s.Ite(And(Lt(best, zero), exit), d, best);
            Check(And(layer, history), Eq(next, _s.Ite(And(none, exit), d, best)),
                "lost the earliest boundary", plan.Drain);
        }
        else
        {
            // Each discovery removes one target from the remaining count.
            // The last dequeue is the greatest shortest distance, including
            // the source-only case. An empty initial queue leaves time zero.
            var targets = Fresh("targets");
            var found = Fresh("reached_targets");
            var left = Fresh("unreached_targets");
            var counts = And(And(Le(zero, found), Le(found, targets)),
                And(Le(targets, cap), Eq(left, Minus(targets, found))));
            Check(And(counts, Lt(found, targets)), And(Lt(zero, left),
                Eq(Minus(left, one), Minus(targets, Plus(found, one)))), "lost a target", plan.Arrival);
            Check(counts, Eq(_s.FromCond(Eq(left, zero)), _s.FromCond(Eq(found, targets))),
                "wrong completion decision", plan.Drain);
            var previous = Fresh("last_distance");
            Check(And(layer, And(Le(zero, previous), Le(previous, d))),
                Eq(d, _s.Ite(Lt(previous, d), d, previous)), "lost the maximum distance", plan.Drain);
        }

        // Concrete two-cell witnesses, independent of the helper: in the
        // maze the only possible returns are -1, 0 and the changed step.
        // With one source and one target the changed step is returned.
        if (plan.Increment != 1 && maxRows * maxColumns >= 2)
        {
            string cells = plan.Boundary == null ? "one source next to one target" : "two open cells with the first as entrance";
            Oblige(state, Cond.False, $"wrong distance for {cells} (expected 1, step {plan.Increment})", method, plan.Arrival);
        }
    }

    // Evaluate the actual scalar predicate with the ordinary interpreter.
    // No calls, assumptions, stores or backward branches can restrict its
    // input or mutate traversal state. Require coverage of the entire domain.
    void CheckAcceptance(MethodRef method, Val[] args, Cond domain, Cond expected,
        Action<Cond, Cond, string, int> check)
    {
        foreach (var x in NodeBody(method))
            if (x.Argument < 0 && IntLiteral(x) == null &&
                x.Code is not (Ret or Ceq or Cgt or Clt or Sub) &&
                !(x.Code.IsBranch() && x.Target > x.Pc))
                throw new Unsupported("expected a pure integer boundary comparison");
        Cond covered = Cond.False;
        foreach (var ret in Run(method, args, [], domain, ImmutableDictionary<int, string>.Empty,
                     checks: BodyChecks.NoOverflow | BodyChecks.NoThrow))
        {
            if (ret.Value is not { } result) throw new Unsupported("missing boundary test result");
            check(ret.Path, _s.Compare("=", result, _s.FromCond(expected)), "wrong boundary test", 0);
            covered = _s.Or(covered, ret.Path);
        }
        check(domain, covered, "incomplete boundary test", 0);
    }
}
