using System.Collections.Immutable;

sealed partial class Proof
{
    // Structural lowering establishes a fresh worklist, a mark before each
    // discovery can be revisited, and a complete unit-step scan of each row.
    // The only arithmetic left to interpret is the counter and its consumer.
    void ProveGraph(MethodRef method, int limit, bool components, GraphPlan plan)
    {
        var state = new State { Path = Cond.True, Stack = [], Mem = ImmutableDictionary<int, string>.Empty };
        void Check(Cond path, Cond property, string why, int pc) =>
            Oblige(state.Fork(pc, path), property, "graph induction: " + why, method, pc);
        Val Word(int n) => Smt.Const(unchecked((uint)n), 32);
        Cond Eq(Val a, Val b) => _s.Compare("=", a, b);
        Cond Lt(Val a, Val b) => _s.Compare("bvslt", a, b);
        Cond Le(Val a, Val b) => _s.Compare("bvsle", a, b);
        Cond And(Cond a, Cond b) => _s.And(a, b);
        Val Plus(Val a, Val b) => _s.Binary("bvadd", a, b);
        Val Minus(Val a, Val b) => _s.Binary("bvsub", a, b);
        var zero = Word(0);
        var one = Word(1);
        var n = _s.Fresh("vertices", 32);
        var count = _s.Fresh("graph_counter", 32);
        var used = _s.Fresh("graph_used", 32);
        var size = And(Le(one, n), Le(n, Word(limit)));
        // Every such size has a witness: take a graph of isolated vertices.
        _bodyPaths.Add(size);

        // A failed induction step alone is inconclusive. These actual inputs
        // can instead refute the comparison. With a single edge 0 -> 1 the
        // second vertex is discovered once. In a matrix use its reverse too.
        for (int vertices = 1; vertices <= Math.Min(2, limit); ++vertices)
        for (int edge = 0; edge < vertices; ++edge)
        {
            int actual = components
                ? unchecked(plan.Initial + (vertices - edge) * plan.Change + plan.Result)
                : unchecked(vertices - plan.Initial - edge * plan.Change) == plan.Result ? 1 : 0;
            int expected = components ? vertices - edge : vertices == 1 + edge ? 1 : 0;
            if (actual == expected) continue;
            string edges = edge == 0 ? "no edges" : components ? "0 -- 1" : "0 -> 1";
            Oblige(state, Cond.False, $"wrong graph result on {vertices} vertices with {edges} (expected {expected}, returned {actual})",
                method, plan.Exit);
            return;
        }

        CheckFrontier(Check, plan.Drain);
        CheckWorklist(Word(limit), Check, plan.Drain);
        // Directed: used is the number of distinct marked vertices including
        // vertex zero. Undirected: used counts completed components. The
        // outer scan visits every vertex and starts exactly one flood per
        // component, since all marked components are closed at exhaustion.
        Val Expected(Val k) => components ? k : Minus(n, k);
        Val first = components ? zero : one;
        var initial = components ? Word(plan.Initial) : Minus(n, Word(plan.Initial));
        Check(size, Eq(initial, Expected(first)), "incorrect counter at entry", plan.Drain);
        var invariant = And(size, And(Le(first, used), And(Le(used, n), Eq(count, Expected(used)))));
        var step = components ? Plus(count, Word(plan.Change)) : Minus(count, Word(plan.Change));
        Check(And(invariant, Lt(used, n)), Eq(step, Expected(Plus(used, one))),
            "counter does not track discovery", plan.Drain);
        // All induction values are in [0,n]. A modular result in this
        // interval is exact for addition/subtraction of one signed constant
        // to a nonnegative counter unless the mathematical result wrapped.
        Check(And(invariant, Lt(used, n)), Eq(Word(plan.Change), one),
            "expected one count per discovery", plan.Drain);
        var result = components ? Eq(Plus(count, Word(plan.Result)), used) :
            Eq(_s.FromCond(Eq(count, Word(plan.Result))), _s.FromCond(Eq(used, n)));
        Check(invariant, result, "incorrect result at exhaustion", plan.Exit);
    }
}
