using System.Collections.Immutable;
using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    void ProveCollisions(MethodRef method, int limit, int magnitude, CollisionPlan plan)
    {
        var state = new State { Path = Cond.True, Stack = [], Mem = ImmutableDictionary<int, string>.Empty };
        void Check(Cond path, Cond property, string why) =>
            Oblige(state.Fork(plan.Retry, path), property, "collision induction: " + why, method, plan.Retry);
        Val Word(int n) => Smt.Const(unchecked((uint)n), 32);
        Val Fresh(string name) => _s.Fresh("collision_" + name, 32);
        Cond Eq(Val a, Val b) => _s.Compare("=", a, b);
        Cond Lt(Val a, Val b) => _s.Compare("bvslt", a, b);
        Cond Le(Val a, Val b) => _s.Compare("bvsle", a, b);
        Cond And(Cond a, Cond b) => _s.And(a, b);
        Cond Or(Cond a, Cond b) => _s.Or(a, b);
        Cond Not(Cond x) => _s.Not(x);
        Cond Same(Cond a, Cond b) => Eq(_s.FromCond(a), _s.FromCond(b));
        Val Plus(Val a, Val b) => _s.Binary("bvadd", a, b);
        Val Minus(Val a, Val b) => _s.Binary("bvsub", a, b);
        var zero = Word(0);
        var one = Word(1);
        Cond Legal(Val x) => And(Not(Eq(x, zero)), And(Le(Word(-magnitude), x), Le(x, Word(magnitude))));
        Cond Meets(Val x, Val y) => And(Lt(zero, x), Lt(y, zero));
        var top = Fresh("top");
        var rock = Fresh("incoming");
        var previous = Fresh("previous");
        var pair = And(Legal(top), Legal(rock));
        var fight = Meets(top, rock);
        var length = Fresh("length");
        var input = And(Le(zero, length), Le(length, Word(limit)));
        _bodyPaths.Add(input); // every length has a witness consisting of ones

        // The test and score are executed by the ordinary interpreter.
        // Restrict them to forward scalar code with no external assumptions.
        foreach (var helper in new[] { plan.Test, plan.Compare })
        foreach (var x in NodeBody(helper))
            if (x.Argument < 0 && IntLiteral(x) == null && !x.LoadsLocal && !x.StoresLocal &&
                x.Code is not (Ret or Nop or Clt or Cgt or Ceq or Add or Sub) &&
                !(x.Code.IsBranch() && x.Target > x.Pc))
                throw new Unsupported("expected a pure scalar collision rule");

        List<Return> Execute(MethodRef helper, Val x, Val y, Cond path) =>
            Run(helper, [x, y], [], path, state.Mem, checks: BodyChecks.NoOverflow | BodyChecks.NoThrow);

        // These pairs occur as entire legal inputs. A missed collision
        // leaves two elements, and any spurious collision removes at least
        // one. A wrong sign picks the wrong survivor or mishandles a tie.
        foreach (int x in new[] { -1, 1, magnitude })
        foreach (int y in new[] { -magnitude, -1, 1 })
        {
            if (Execute(plan.Test, Word(x), Word(y), Cond.True) is not [{ Path.K: true, Value.K: { } test }])
                throw new Unsupported("inconclusive collision test");
            bool expected = x > 0 && y < 0;
            bool wrong = expected != (test != 0);
            if (expected && !wrong)
            {
                if (Execute(plan.Compare, Word(x), Word(y), Cond.True) is not [{ Path.K: true, Value.K: { } score }])
                    throw new Unsupported("inconclusive collision outcome");
                wrong = Math.Sign(unchecked((int)score)) != Math.Sign(x + y);
            }
            if (!wrong) continue;
            Oblige(state, Cond.False, $"wrong collision result for [{x}, {y}]", method, plan.Retry);
            return;
        }

        var tested = Cond.False;
        foreach (var ret in Execute(plan.Test, top, rock, pair))
        {
            Check(ret.Path, Same(_s.NonZero(ret.RequireValue()), fight), "wrong collision boundary");
            tested = Or(tested, ret.Path);
        }
        Check(pair, tested, "incomplete collision test");

        // Prefix induction: before an arrival the stack is a settled
        // reduction of the consumed prefix. Only its last pair can now
        // collide. Two reductions can never share a position. Disjoint
        // reductions commute since each replaces only its own two entries.
        // Their common reduct is shorter, giving uniqueness by induction.
        Check(fight, Not(Meets(previous, top)), "overlapping collision choices");

        // A collision deletes a contiguous block of one or two entries.
        // Project two disjoint deletions onto an arbitrary position in
        // their common result. Following the surviving element backwards
        // must give the same original index in either order. A deletion
        // to the left shifts the second deletion but not its contents.
        var a = Fresh("first_delete");
        var b = Fresh("second_delete");
        var first = Fresh("first_size");
        var second = Fresh("second_size");
        var index = Fresh("survivor_index");
        Cond Width(Val count) => Or(Eq(count, one), Eq(count, Word(2)));
        Cond Position(Val start) => And(Le(zero, start), Lt(start, length));
        var cuts = And(input, And(And(Position(a), Position(b)), And(Width(first), Width(second))));
        var separate = And(cuts, And(Le(Plus(a, first), b), Le(Plus(b, second), length)));
        var reduced = Minus(Minus(length, first), second);
        Val Original(Val at, Val start, Val count) => _s.Ite(Lt(at, start), at, Plus(at, count));
        var leftFirst = Original(Original(index, Minus(b, first), second), a, first);
        var rightFirst = Original(Original(index, a, first), b, second);
        Check(separate, And(Le(zero, reduced), Eq(reduced, Minus(Minus(length, second), first))),
            "collision order changes the length");
        Check(And(separate, And(Le(zero, index), Lt(index, reduced))),
            And(Position(leftFirst), Eq(leftFirst, rightFirst)), "collision order changes a survivor");

        var i = Fresh("consumed");
        var n = Fresh("stack_count");
        var scan = And(input, And(And(Le(zero, i), Lt(i, length)), And(Le(zero, n), Le(n, i))));
        Check(scan, Le(Plus(n, one), length), "survivors exceed input length");
        var last = Minus(n, one);
        Check(And(scan, Lt(zero, n)), And(Le(zero, last), Lt(last, n)), "invalid stack index");

        // After a loss or tie the surviving prefix is still settled. On a
        // win the newcomer is retried against the shorter settled prefix.
        // Its exposed predecessor may have either sign. Bound all reads and
        // show strict progress in stack size plus the pending arrival.
        var duel = And(pair, fight);
        var compared = Cond.False;
        foreach (var ret in Execute(plan.Compare, top, rock, duel))
        {
            compared = Or(compared, ret.Path);
            var score = ret.RequireValue();
            var pop = Le(score, zero);
            var alive = Lt(score, zero);
            var incoming = Minus(zero, rock);
            Check(ret.Path, And(Same(pop, Le(top, incoming)), Same(alive, Lt(top, incoming))),
                "wrong survivors by magnitude");
            var before = And(ret.Path, And(scan, Lt(zero, n)));
            var after = _s.Ite(pop, Minus(n, one), n);
            Check(before, And(Le(zero, after), Lt(Plus(after, _s.FromCond(alive)), Plus(n, one))),
                "collision does not shorten the pending sequence");
            Check(And(before, alive), And(pop, Lt(after, n)), "retry failed to remove the old top");
            Check(And(before, And(Le(Word(2), n), Legal(previous))),
                Same(And(alive, Meets(previous, rock)), And(Lt(zero, previous), Lt(top, incoming))),
                "incorrect retry at exposed predecessor");
        }
        Check(duel, compared, "incomplete collision outcome");
    }
}
