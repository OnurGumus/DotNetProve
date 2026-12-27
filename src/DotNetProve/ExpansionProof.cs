using System.Collections.Immutable;

sealed partial class Proof
{
    void ProveExpansion(MethodRef method, int limit, int repeat, int output, ExpansionPlan plan)
    {
        var state = new State { Path = Cond.True, Stack = [], Mem = ImmutableDictionary<int, string>.Empty };
        void Check(Cond path, Cond property, string why) =>
            Oblige(state.Fork(plan.Loop, path), property, "expansion induction: " + why, method, plan.Loop);
        Val Word(int n) => Smt.Const(unchecked((uint)n), 32);
        Val Fresh(string name) => _s.Fresh("expansion_" + name, 32);
        Cond Eq(Val a, Val b) => _s.Compare("=", a, b);
        Cond Lt(Val a, Val b) => _s.Compare("bvslt", a, b);
        Cond Le(Val a, Val b) => _s.Compare("bvsle", a, b);
        Cond And(Cond a, Cond b) => _s.And(a, b);
        Val Plus(Val a, Val b) => _s.Binary("bvadd", a, b);
        Val Minus(Val a, Val b) => _s.Binary("bvsub", a, b);
        Val Times(Val a, Val b) => _s.Binary("bvmul", a, b);
        var zero = Word(0);
        var one = Word(1);
        Cond Bounded(Val x, int max) => And(Le(zero, x), Le(x, Word(max)));
        _bodyPaths.Add(Cond.True); // "a" is legal for every supported set of bounds.

        // Give a concrete legal word for a failed summary only after the
        // entire decoder, including both writes and its return, was read.
        if (plan.Swapped || !plan.Advances || plan.Radix != 10)
        {
            string witness;
            if ((plan.Swapped || !plan.Advances) && limit >= 4 && repeat >= 2 && output >= 2)
                witness = "2[a]"; // swapped gives "a", a stalled copy leaves the second cell zero
            else if (plan.Radix != 10 && limit >= 5 && repeat >= 10 && output >= 10 && plan.Radix is >= 1 and <= 100)
                witness = "10[a]";
            else throw new Unsupported("unverified expansion rule within the supplied bounds");
            Oblige(state, Cond.False, $"wrong decoded text for {witness}", method, plan.Loop);
            return;
        }

        // Structural induction on a sequence of letters and k[sequence].
        // At each term boundary count is zero, text is the expansion of
        // the completed siblings and all older frames are unchanged.
        // Each nonempty prefix of k is <= k, including after leading zeros.
        var prefix = Fresh("prefix");
        var digit = Fresh("digit");
        var decimalStep = Plus(Times(prefix, Word(10)), digit);
        var digits = And(And(Bounded(prefix, repeat / 10), Bounded(digit, 9)), Le(decimalStep, Word(repeat)));
        var shifted = Plus(Times(prefix, Word(plan.Radix)), Plus(Word('0'), digit));
        Check(digits, And(Le(Word('0'), shifted), Eq(Minus(shifted, Word('0')), decimalStep)),
            "decimal prefix changed");

        // Every open frame consumed an input character. The recursive
        // child starts empty, consumes only its own balanced terms and
        // returns at the saved depth. Pop therefore restores that very pair.
        var i = Fresh("index");
        var depth = Fresh("depth");
        var scan = And(And(Bounded(i, limit - 1), Bounded(depth, limit)), Le(depth, i));
        var pushed = Plus(depth, one);
        Check(scan, And(Lt(i, Plus(i, one)), Le(Plus(i, one), Word(limit))), "input step");
        Check(scan, And(Lt(zero, pushed), And(Le(pushed, Plus(i, one)), Eq(Minus(pushed, one), depth))),
            "unbalanced frame");
        var older = Fresh("older");
        Check(And(scan, And(Le(zero, older), Lt(older, depth))), Lt(older, Minus(pushed, one)),
            "write overlaps an older frame");

        // Since counts are positive every partial expansion is a substring
        // of the final one. The largest intermediate Int32 product is at
        // most 10000 * 100000, even before using the final output bound.
        var parent = Fresh("parent");
        var size = Fresh("size");
        var count = Fresh("count");
        var capacity = Plus(parent, Times(count, size));
        var frame = And(And(Bounded(parent, output), Bounded(size, output)),
            And(And(Le(one, count), Le(count, Word(repeat))), Le(capacity, Word(output))));
        Check(frame, And(Le(parent, capacity), Le(size, capacity)), "frame does not contain both parts");
        Check(Bounded(parent, output - 1), And(Lt(parent, Plus(parent, one)), Le(Plus(parent, one), Word(output))),
            "literal append");

        // The frame starts with the parent copied at offset zero. A loop
        // iteration takes one copy from the unexpanded suffix. Prove both
        // the arithmetic recurrence and the character projection separately
        // so that no division by a possibly empty child's length is needed.
        var j = Fresh("copies");
        var copies = And(frame, And(Le(zero, j), Lt(j, count)));
        var remaining = Minus(count, j);
        Check(copies, And(Le(Plus(j, one), count), And(Lt(zero, remaining),
            Eq(Minus(remaining, one), Minus(count, Plus(j, one))))), "copy progress");

        // Invariant: start + length(remaining copies) = capacity.
        // Expand (r+1)*size as size + r*size before bit-blasting.
        // The base uses count copies, the exit has zero remaining.
        var start = Fresh("start");
        var suffix = Fresh("suffix_length");
        var end = Plus(start, size);
        var step = Plus(size, suffix);
        var copy = And(And(Bounded(start, output), Bounded(size, output)),
            And(Bounded(suffix, output), Eq(Plus(start, step), capacity)));
        Check(frame, Eq(Plus(parent, Times(Minus(count, zero), size)), capacity), "initial offset");
        Check(And(frame, copy), And(And(Le(start, end), Le(end, capacity)),
            Eq(Plus(end, suffix), capacity)), "copy exceeds remaining space");
        Check(Eq(Plus(start, Times(Minus(count, count), size)), capacity),
            Eq(start, capacity), "incomplete frame");
        var at = Fresh("position");
        var inBlock = And(Le(start, at), Lt(at, end));
        var source = Minus(at, start);
        Check(And(copy, inBlock), And(And(Le(zero, source), Lt(source, size)), Eq(Plus(start, source), at)),
            "wrong source character");
        var index = Fresh("child_index");
        Check(And(copy, And(Le(zero, index), Lt(index, size))),
            And(Lt(Plus(start, index), end), Eq(Minus(Plus(start, index), start), index)),
            "lost child character");
        Check(And(copy, And(Le(zero, at), Lt(at, start))), _s.Not(inBlock), "prefix overwritten");
    }
}
