using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record DirectionPlan(int Forward, int Reverse, int Drain);

    sealed partial class TraversalReader
    {
        // Each input pair contributes exactly two entries to previously
        // distinct rows. Keep their weights independent of the edge order.
        public DirectionPlan ReadDirections()
        {
            const string list = "System.Collections.Generic.List`1";
            const string roads = list + "<" + Pair + ">";
            void Edges()
            {
                if (Take().Argument != input + 1) throw Bad("expected the tree edge list");
            }
            Input(); Allocate(roads); int graph = Bind();
            Literal(0); int i = Bind(), init = Jump(Br, Br_s), make = Here.Pc;
            Load(graph); Load(i); Collection(Newobj, list + "::.ctor()Void", Pair);
            if (Here.Code == Stelem_ref) pos++;
            else if (Here.Code != Stelem || Module.TypeName(MetadataTokens.EntityHandle(Take().Operand)) != roads)
                throw Bad("expected a fresh list per vertex");
            Advance(i); Target(init); Load(i); Input(); Back(make, Blt, Blt_s);

            Literal(0); int e = Bind(), test = Jump(Br, Br_s), insert = Here.Pc;
            Edges(); Load(e); Row(); int edge = Bind();
            int Entry(int from)
            {
                Load(graph); Load(edge); Literal(from); Op(Ldelem_i4); Row(roads);
                Load(edge); Literal(1 - from); Op(Ldelem_i4);
                int weight = Constant(); PairCtor();
                Collection(Callvirt, list + "::Add(!0)Void", Pair);
                return weight;
            }
            int forward = Entry(0), reverse = Entry(1);
            Advance(e); Target(test); Load(e); Edges(); Op(Ldlen); Op(Conv_i4); Back(insert, Blt, Blt_s);

            worklist = Stack;
            Member(Newobj, Stack + "::.ctor()Void"); int pending = Bind();
            Load(pending); Literal(0); Literal(-1); PairCtor(); Member(Callvirt, Stack + "::Push(!0)Void");
            Literal(0); int total = Bind(), drain = Jump(Br, Br_s), pop = Here.Pc;
            Load(pending); Member(Callvirt, Stack + "::Pop()!0");
            var vertex = Items(2);
            Load(graph); Load(vertex[0]); Row(roads); int adjacent = Bind();
            Literal(0); int j = Bind(), scan = Jump(Br, Br_s), body = Here.Pc;
            Load(adjacent); Load(j); Collection(Callvirt, list + "::get_Item(Int32)!0", Pair);
            var road = Items(2);
            Load(road[0]); Load(vertex[1]); int skip = Jump(Beq, Beq_s);
            Load(total); Load(road[1]); Op(Add); Assign(total);
            Load(pending); Load(road[0]); Load(vertex[0]); PairCtor(); Member(Callvirt, Stack + "::Push(!0)Void");
            Join(skip); Advance(j); Target(scan);
            Load(j); Load(adjacent); Collection(Callvirt, list + "::get_Count()Int32", Pair);
            Back(body, Blt, Blt_s);
            Target(drain); Load(pending); Member(Callvirt, Stack + "::get_Count()Int32");
            Literal(0); Back(pop, Bgt, Bgt_s);
            Load(total); Op(Ret);
            if (pos != code.Count) throw Bad("trailing instructions in a tree traversal");
            return new(forward, reverse, drain);
        }
    }

    // The rooted subtrees at pending vertices partition the unprocessed
    // vertices. At the root the sentinel -1 excludes no edge. At any
    // other vertex the edge back to the parent is the only non-child edge:
    // another would give a second undirected path to the root.
    void ProveDirections(MethodRef method, int limit, DirectionPlan plan)
    {
        var state = new State { Path = Cond.True, Stack = [], Mem = ImmutableDictionary<int, string>.Empty };
        void Check(Cond path, Cond property, string why, int pc) =>
            Oblige(state.Fork(pc, path), property, "graph induction: " + why, method, pc);
        Val Word(int n) => Smt.Const(unchecked((uint)n), 32);
        Cond And(Cond a, Cond b) => _s.And(a, b);
        Cond Eq(Val a, Val b) => _s.Compare("=", a, b);
        Cond Le(Val a, Val b) => _s.Compare("bvsle", a, b);
        Val Plus(Val a, Val b) => _s.Binary("bvadd", a, b);
        var n = _s.Fresh("vertices", 32);
        var zero = Word(0);
        var one = Word(1);
        var domain = And(Le(one, n), Le(n, Word(limit)));
        _bodyPaths.Add(domain); // orient a path on n vertices

        if (limit >= 2 && (plan.Forward != 1 || plan.Reverse != 0))
        {
            bool outward = plan.Forward != 1;
            string edge = outward ? "0 -> 1" : "1 -> 0";
            Oblige(state, Cond.False, $"wrong reversal count on {edge} (expected {(outward ? 1 : 0)}, returned {(outward ? plan.Forward : plan.Reverse)})",
                method, plan.Drain);
            return;
        }
        CheckWorklist(Word(limit), Check, plan.Drain);
        // Cutting an edge separates its child from zero. A feasible
        // orientation must point across that cut toward the parent. When
        // every edge does so, following parent links reaches zero.
        var fromParent = _s.NonZero(_s.Fresh("from_parent", 1));
        var flip = _s.NonZero(_s.Fresh("flip", 1));
        var weight = _s.Ite(fromParent, Word(plan.Forward), Word(plan.Reverse));
        var towardRoot = _s.Or(And(fromParent, flip), And(_s.Not(fromParent), _s.Not(flip)));
        var used = _s.Fresh("edges_charged", 32);
        var total = _s.Fresh("forced_flips", 32);
        var more = And(domain, And(Le(zero, total), And(Le(total, used), _s.Compare("bvslt", used, _s.Binary("bvsub", n, one)))));
        Check(more, Eq(_s.FromCond(towardRoot), _s.FromCond(Eq(weight, _s.Ite(flip, one, zero)))),
            "charge is not the forced reversal", plan.Drain);
        var after = Plus(total, weight);
        Check(more, And(Le(total, after), Le(after, Plus(used, one))),
            "total exceeds the charged edges", plan.Drain);
    }
}
