using System.Collections.Immutable;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    List<Return> CheckGridTraversal(Frame frame, Val[] args, Cond entry, ImmutableDictionary<int, string> mem)
    {
        var domain = _grid!;
        var method = frame.Method;
        var m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        var sig = md.DecodeSignature(new TypeText(m), null);
        if (domain.Induction != null || domain.Land is not int land || domain.Diagonals == null ||
            sig.ReturnType != "Int32" || sig.ParameterTypes is not ["Char[][]"] ||
            !ReferenceEquals(args[^1], domain.Input) || frame.Regions.Length != 0 || frame.Pass != null ||
            frame.NoAlloc || frame.TypedThrows || _quiet != 0 || _indices.Count != 0 ||
            Instructions(frame, false) is not { } code)
            throw new Unsupported("expected an inline integer grid traversal after the component count query");
        var plan = new TraversalReader(this, frame, code, args.Length - 1).Read();
        int start = _obligations.Count;
        var result = ProveFlood(plan, method, domain, land, entry, mem);
        domain.Induction = (start, _obligations.Count);
        return result;
    }

    // Project the search onto an arbitrary land vertex and an arbitrary
    // directed edge u -> v. Old components are closed under edges. For a
    // single directed search there are no old marks and active means
    // reachable from the seed, which is closed in the forward direction. The
    // seed's component was unmarked at the start of this search.
    void CheckFrontier(Action<Cond, Cond, string, int> check, int pc)
    {
        Cond Flag(string name) => _s.NonZero(_s.Fresh("edge_" + name, 1));
        Cond And(Cond a, Cond b) => _s.And(a, b);
        Cond Or(Cond a, Cond b) => _s.Or(a, b);
        Cond Not(Cond a) => _s.Not(a);
        Cond Implies(Cond a, Cond b) => Or(Not(a), b);
        Cond old = Flag("old"), active = Flag("active"), root = Flag("seed");
        Cond labels = And(Not(And(old, active)), Implies(root, active));
        Cond Vertex(Cond marked, Cond waiting) =>
            And(Implies(Or(old, root), marked),
                And(Implies(marked, Or(old, active)), Implies(waiting, And(marked, active))));
        Cond Edge(Cond marked, Cond waiting, Cond other) =>
            Implies(And(marked, Not(waiting)), other);

        // Initially only the seed is waiting. Old marks already form
        // whole components, so an old vertex has no unmarked neighbour.
        check(labels, Vertex(Or(old, root), root), "invalid initial frontier", pc);
        check(labels, Edge(Or(old, root), root, Or(old, Flag("other_seed"))), "invalid initial boundary", pc);

        Cond u = Flag("u"), v = Flag("v"), waiting = Flag("waiting");
        Cond pop = Flag("pop_u"), touches = Flag("touches_u");
        // A popped point is waiting. A land neighbour of the popped point
        // is in its component. Only unmarked neighbours are added.
        var before = And(labels, And(Vertex(u, waiting), And(Implies(pop, waiting), Implies(touches, active))));
        var add = And(touches, Not(u));
        var markedAfter = Or(u, add);
        var waitingAfter = Or(And(waiting, Not(pop)), add);
        check(before, Vertex(markedAfter, waitingAfter), "discovery leaves the seed component", pc);
        // If u was popped, the displacement scan visits v. Otherwise v
        // may also be adjacent to the popped point. Marks never disappear.
        Cond otherAfter = Or(v, Or(pop, Flag("touches_v")));
        check(And(before, Edge(u, waiting, v)), Edge(markedAfter, waitingAfter, otherAfter),
            "a processed cell has an unmarked land neighbour", pc);

        // Induction on the number of edges in a path from the seed at
        // exhaustion. This includes singleton components (the base case).
        var empty = And(labels, Vertex(u, Cond.False));
        check(And(empty, root), u, "the seed was lost", pc);
        check(And(empty, And(u, Edge(u, Cond.False, v))), v, "reachability is not preserved along an edge", pc);
        check(And(empty, Not(active)), Implies(u, old), "marked an unrelated component", pc);
    }

    void CheckWorklist(Val capacity, Action<Cond, Cond, string, int> check, int pc)
    {
        Val zero = Smt.Const(0, 32), one = Smt.Const(1, 32);
        Val Fresh(string name) => _s.Fresh(name, 32);
        Cond Le(Val x, Val y) => _s.Compare("bvsle", x, y);
        Cond Lt(Val x, Val y) => _s.Compare("bvslt", x, y);
        Cond Eq(Val x, Val y) => _s.Compare("=", x, y);
        Val Plus(Val x, Val y) => _s.Binary("bvadd", x, y);
        Val Minus(Val x, Val y) => _s.Binary("bvsub", x, y);
        Cond Both(Cond a, Cond b) => _s.And(a, b);
        Cond Between(Val v, Val lo, Val hi) => Both(Le(lo, v), Le(v, hi));
        // The queue contains the marked cells not yet popped, once each.
        // A fresh mark consumes one of the finite supply of unmarked cells.
        // The potential falls on each pop and is unchanged by an enqueue.
        Val marked = Fresh("marked"), pending = Fresh("pending");
        Cond QueueBounds(Val v, Val q) => Both(Between(v, zero, capacity), Between(q, zero, v));
        Val Potential(Val v, Val q) => Plus(Minus(capacity, v), q);
        var queue = QueueBounds(marked, pending);
        var push = Both(queue, Lt(marked, capacity));
        var pop = Both(queue, Lt(zero, pending));
        check(push, Both(QueueBounds(Plus(marked, one), Plus(pending, one)),
            Eq(Potential(Plus(marked, one), Plus(pending, one)), Potential(marked, pending))),
            "enqueue exceeds the remaining cells", pc);
        check(pop, Both(QueueBounds(marked, Minus(pending, one)),
            Both(Le(zero, Potential(marked, Minus(pending, one))),
                Lt(Potential(marked, Minus(pending, one)), Potential(marked, pending)))),
            "queue drain does not make progress", pc);
    }

    // Finite graph induction. Between searches, visited is a union of
    // entire components and contains every land cell earlier in raster
    // order. Each search starts on a fresh land cell. Every discovery is
    // either that seed or a neighbour of a previously discovered point.
    // At queue exhaustion this set is closed under all land edges: on
    // any path from the seed a first missed vertex would have been
    // discovered when its predecessor was popped. This proves both
    // inclusions without bounding the length or shape of a path.
    List<Return> ProveFlood(FloodPlan plan, MethodRef method, GridDomain grid, int land,
        Cond entry, ImmutableDictionary<int, string> mem)
    {
        var state = new State { Path = entry, Stack = [], Mem = mem };
        Val Int(int n) => Smt.Const(unchecked((uint)n), 32);
        Val Fresh(string name) => _s.Fresh(name, 32);
        Cond Le(Val x, Val y) => _s.Compare("bvsle", x, y);
        Cond Lt(Val x, Val y) => _s.Compare("bvslt", x, y);
        Cond Eq(Val x, Val y) => _s.Compare("=", x, y);
        Val Plus(Val x, Val y) => _s.Binary("bvadd", x, y);
        Val Minus(Val x, Val y) => _s.Binary("bvsub", x, y);
        Cond Both(Cond a, Cond b) => _s.And(a, b);
        Cond Not(Cond c) => _s.Not(c);
        Cond Same(Cond a, Cond b) => Eq(_s.FromCond(a), _s.FromCond(b));
        Val zero = Int(0), one = Int(1), capacity = Int(grid.Rows * grid.Cols);
        Cond Between(Val v, Val lo, Val hi) => Both(Le(lo, v), Le(v, hi));
        void Check(Cond path, Cond property, string message, int pc) =>
            Oblige(state.Fork(pc, Both(entry, path)), property, "grid induction: " + message, method, pc);

        Val rows = Fresh("grid_rows"), cols = Fresh("grid_cols");
        Val r = Fresh("grid_row"), c = Fresh("grid_col");
        Cond shape = Both(Between(rows, one, Int(grid.Rows)), Between(cols, one, Int(grid.Cols)));
        Cond Inside(Val y, Val x) => Both(_s.Compare("bvult", y, rows), _s.Compare("bvult", x, cols));
        Cond cell = Both(shape, Inside(r, c));
        // Both neighbours and seeds use universally chosen values. No
        // assumption of independence between positions is needed, so
        // multiple rows may even refer to the same char[].
        Cond isLand = _s.NonZero(_s.Fresh("grid_land", 1)), seen = _s.NonZero(_s.Fresh("grid_seen", 1));
        Val value = _s.Ite(isLand, Int(land), Int(land == '1' ? '0' : '1'));

        Cond Discovery(List<GridGuard> guards, Val y, Val x, bool seed)
        {
            Val Local(int slot) => slot == plan.Rows ? rows : slot == plan.Cols ? cols :
                slot == (seed ? plan.Row : plan.NextRow) ? y : slot == (seed ? plan.Col : plan.NextCol) ? x :
                throw new Unsupported("untracked coordinate in a grid guard");
            Cond take = Cond.True;
            foreach (var g in guards)
            {
                if (g.Read != GridRead.Coordinate)
                    Check(Both(cell, take), Inside(y, x), "array access may be out of range", g.Pc);
                Cond skip;
                if (g.Read == GridRead.Visited)
                    skip = g.Branch switch
                    {
                        Brtrue or Brtrue_s => seen,
                        Brfalse or Brfalse_s => Not(seen),
                        _ => throw new Unsupported("unrecognized visit test")
                    };
                else
                {
                    Val a = g.Read == GridRead.Cell ? value : Local(g.Local);
                    Val b = g.Limit is int slot ? Local(slot) : Int(g.Literal);
                    skip = g.Branch switch
                    {
                        Beq or Beq_s => Eq(a, b),
                        Bne_un or Bne_un_s => Not(Eq(a, b)),
                        Blt or Blt_s => Lt(a, b),
                        Bge or Bge_s => Le(b, a),
                        Bgt or Bgt_s => Lt(b, a),
                        Ble or Ble_s => Le(a, b),
                        _ => throw new Unsupported("unrecognized grid comparison")
                    };
                }
                take = Both(take, Not(skip));
            }
            // The reader checks identical coordinates for Get, Set and
            // Enqueue. No other store, call or exit occurs in this block.
            Check(cell, Same(take, Both(Inside(y, x), Both(isLand, Not(seen)))),
                seed ? "seed test may count a cell incorrectly" : "neighbour test may miss or repeat a discovery", guards[0].Pc);
            return take;
        }

        var seed = Discovery(plan.Seed, r, c, true);
        var edges = new HashSet<(int, int)> { (1, 0), (-1, 0), (0, 1), (0, -1) };
        if (grid.Diagonals == true)
            edges.UnionWith([(1, 1), (-1, 1), (1, -1), (-1, -1)]);
        if (!edges.SetEquals(plan.Directions))
            throw new Unsupported($"the grid offsets must cover exactly the {edges.Count} selected neighbours");
        foreach (var (dy, dx) in plan.Directions.Distinct())
            Discovery(plan.Neighbour, Plus(r, Int(dy)), Plus(c, Int(dx)), false);

        CheckFrontier(Check, plan.QueuePc);

        CheckWorklist(capacity, Check, plan.QueuePc);

        // At a scan boundary, completed + remaining = the original
        // component count. The closure argument above discharges exactly
        // one remaining component iff the implementation starts a search.
        Val total = grid.Components, remaining = Fresh("remaining"), count = Fresh("completed");
        Cond bounds = Between(total, zero, capacity);
        Cond Invariant(Val done, Val left) => Both(Between(left, zero, total), Eq(done, Minus(total, left)));
        Check(bounds, Invariant(Int(plan.Initial), total), "incorrect initial count", plan.TestPc);
        Cond start = Both(cell, Both(bounds, Invariant(count, remaining)));
        Cond fresh = Both(isLand, Not(seen));
        start = Both(start, _s.Or(Not(fresh), Lt(zero, remaining)));
        Val after = _s.Ite(seed, Plus(count, Int(plan.Increment)), count);
        Val rest = _s.Ite(fresh, Minus(remaining, one), remaining);
        Check(start, Invariant(after, rest), "incorrect count after a search", plan.TestPc);
        // The unit-step nested scans cover every cell. No unvisited
        // component can remain. Preserve the actual return expression.
        Cond exit = Both(entry, Both(bounds, Invariant(count, zero)));
        Val result = Plus(count, Int(plan.ReturnOffset));
        Check(Both(bounds, Invariant(count, zero)), plan.ReturnOffset < 0 ? Le(result, count) : Le(count, result),
            "return value overflows", plan.TestPc);
        return [new(exit, result, mem)];
    }
}
