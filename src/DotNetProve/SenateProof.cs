using System.Collections.Immutable;
using System.Reflection.Metadata;

sealed partial class Proof
{
    void ProveSenate(MethodRef method, int limit, SenatePlan plan)
    {
        var state = new State { Path = Cond.True, Stack = [], Mem = ImmutableDictionary<int, string>.Empty };
        void Check(Cond path, Cond property, string why) =>
            Oblige(state.Fork(plan.Loop, path), property, "senate induction: " + why, method, plan.Loop);
        Val Word(int n) => Smt.Const(unchecked((uint)n), 32);
        Val Fresh(string name) => _s.Fresh("senate_" + name, 32);
        Cond Eq(Val a, Val b) => _s.Compare("=", a, b);
        Cond Lt(Val a, Val b) => _s.Compare("bvslt", a, b);
        Cond Le(Val a, Val b) => _s.Compare("bvsle", a, b);
        Cond And(Cond a, Cond b) => _s.And(a, b);
        Cond If(Cond a, Cond b) => _s.Or(_s.Not(a), b);
        Val Plus(Val a, Val b) => _s.Binary("bvadd", a, b);
        Val Minus(Val a, Val b) => _s.Binary("bvsub", a, b);
        var zero = Word(0);
        var one = Word(1);
        var n = Fresh("seats");
        var input = And(Le(one, n), Le(n, Word(limit)));
        _bodyPaths.Add(input); // all R is a witness for each length
        if (plan.Party != 'R' || plan.Compare != ILOpCode.Clt)
        {
            if (plan.Party == 'R' && limit < 2) throw new Unsupported("no opposing pair in the seating bound");
            string witness = plan.Party != 'R' ? "R" : "RD";
            Oblige(state, Cond.False, $"wrong winning party for {witness}", method, plan.Loop);
            return;
        }

        // The indexed scan enqueues each seat exactly once, in increasing
        // order. At every guard, the queues are a sorted partition of
        // live seats with distinct turn times spanning less than n.
        var i = Fresh("seat");
        var earlier = Fresh("earlier");
        var scan = And(input, And(Le(zero, i), Lt(i, n)));
        Check(scan, And(Lt(i, Plus(i, one)), Le(Plus(i, one), n)), "seat index");
        Check(And(scan, And(Le(zero, earlier), Lt(earlier, i))), Lt(Minus(i, earlier), n), "initial turn window");

        var a = Fresh("radiant_count");
        var b = Fresh("dire_count");
        var live = Plus(a, b);
        Cond Count(Val x) => And(Le(zero, x), Le(x, n));
        var guard = And(input, And(And(Count(a), Count(b)), And(Le(one, live), Le(live, n))));
        var step = And(guard, And(Lt(zero, a), Lt(zero, b)));
        var played = Minus(n, live);
        // Round the maximum period up to a power of two for a cheap
        // bit-vector bound. After t bans every turn is < (t+1)*stride.
        // Even limit*stride is at most 163,840,000.
        int stride = (int)System.Numerics.BitOperations.RoundUpToPowerOf2((uint)limit);
        Val Ceiling(Val t) => _s.Binary("bvmul", Plus(t, one), Word(stride));
        Check(scan, Lt(i, Ceiling(zero)), "initial turn bound");
        var r = Fresh("r");
        var d = Fresh("d");
        Cond Turn(Val t) => And(Le(zero, t), Lt(t, Ceiling(played)));
        var pair = And(step, And(And(Turn(r), Turn(d)), _s.Not(Eq(r, d))));
        var acts = Lt(r, d);
        var winner = _s.Ite(acts, r, d);
        var next = Plus(winner, n);
        var nextA = Plus(Minus(a, one), _s.FromCond(acts));
        var nextB = Plus(Minus(b, one), _s.FromCond(_s.Not(acts)));
        var after = Plus(nextA, nextB);
        Check(pair, And(And(Count(nextA), Count(nextB)), And(Le(one, after), Eq(after, Minus(live, one)))),
            "each ban must eliminate exactly one turn");
        Check(pair, And(Lt(winner, next), And(Eq(Minus(next, n), winner),
            Lt(next, Ceiling(Plus(played, one))))), "wrong next round or turn overflow");
        var pending = Fresh("pending");
        var survivor = And(pair, And(Turn(pending), And(And(_s.Not(Eq(pending, r)), _s.Not(Eq(pending, d))),
            And(_s.Or(Lt(r, pending), Lt(d, pending)), Lt(Minus(pending, winner), n)))));
        Check(survivor, And(Lt(winner, pending), And(Lt(pending, next), Lt(Minus(next, pending), n))),
            "append must follow all survivors within one round");
        Check(And(guard, _s.Or(Eq(a, zero), Eq(b, zero))),
            _s.Compare("=", _s.FromCond(Lt(zero, a)), _s.FromCond(Eq(b, zero))), "wrong terminal party");

        // Greedy dominance. Compare two schedules with the same period.
        // In A, R has at least as many turns, each no later than its
        // counterpart in B. D has the reverse advantage in B. If B's R
        // acts then A's R acts too. Symmetrically for B's D.
        var ar = Fresh("advantaged_r");
        var bd = Fresh("advantaged_d");
        var ordered = And(Le(ar, r), Le(d, bd));
        Check(ordered, And(If(Lt(r, d), Lt(ar, bd)), If(Lt(bd, ar), Lt(d, r))),
            "earlier party lost priority");

        // Check one party generically, applying the same implication to
        // (A.R, B.R) and (B.D, A.D). Both lose their first entry. The
        // shorter queue can append only when the longer also appends.
        // Its new last entry can face an old tail entry or a new one.
        var more = Fresh("more");
        var less = Fresh("less");
        var good = _s.NonZero(Fresh("good_acts"));
        var other = _s.NonZero(Fresh("other_acts"));
        var sizes = And(input, And(And(Le(one, less), Le(less, more)), Le(more, n)));
        var related = And(sizes, If(other, good));
        Val Updated(Val length, Cond returns) => Plus(Minus(length, one), _s.FromCond(returns));
        var shortAfter = Updated(less, other);
        var longAfter = Updated(more, good);
        Check(related, And(Le(shortAfter, longAfter), And(Count(shortAfter), Count(longAfter))),
            "party size dominance lost");
        var k = Fresh("rank");
        var rank = And(related, And(Le(zero, k), Lt(k, shortAfter)));
        var first = Fresh("first");
        var second = Fresh("second");
        var left = Fresh("earlier_tail");
        var right = Fresh("later_tail");
        Cond InRange(Val x) => And(Le(zero, x), Le(x, Word(limit * stride)));
        var heads = And(And(InRange(first), InRange(second)), Le(first, second));
        var inLong = Lt(Plus(k, one), more);
        var inShort = Lt(Plus(k, one), less);
        var tails = And(If(inShort, Le(left, right)), If(inLong, Lt(left, Plus(first, n))));
        Check(And(rank, And(heads, tails)),
            Le(_s.Ite(inLong, left, Plus(first, n)), _s.Ite(inShort, right, Plus(second, n))),
            "turn dominance lost after a ban");

        // If the worse game wins for this party, the better game cannot
        // terminate first with a loss. If the worse game runs out of
        // opponents, so does the better one. Induct on the live counts.
        Check(And(guard, And(Count(more), Le(a, more))), If(Lt(zero, a), Lt(zero, more)), "lost sole survivor");
        Check(And(guard, And(Count(less), Le(less, b))), If(Eq(b, zero), Eq(less, zero)), "extra opponent");

        // Exchange: a ban at rank j instead of zero leaves opponent k
        // at old rank k or k+1. Banning zero always leaves k+1, never
        // earlier. The acting queue is identical. By induction on smaller
        // games the greedy continuation wins whenever any legal ban wins.
        var j = Fresh("banned_rank");
        var deletion = And(step, And(And(Le(zero, j), Lt(j, b)), And(Le(zero, k), Lt(k, Minus(b, one)))));
        var greedy = Plus(k, one);
        var alternative = _s.Ite(Lt(k, j), k, greedy);
        Check(deletion, And(And(Le(zero, alternative), Le(alternative, greedy)),
            And(Lt(greedy, b), _s.Not(Eq(alternative, j)))), "earliest ban fails to delay opponents");
    }
}
