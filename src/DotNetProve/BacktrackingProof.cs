using System.Collections.Immutable;

sealed partial class Proof
{
    // The result of a call is the sequence it appends. The reader checks
    // that nothing reads the output, that only the next slot is written
    // and that the leaf takes an immutable string or a fresh array copy.
    sealed class SearchProof(Proof proof, SearchPlan plan)
    {
        readonly State state = new() { Path = Cond.True, Stack = [], Mem = ImmutableDictionary<int, string>.Empty };
        readonly Smt s = proof._s;
        static Val W(int n) => Smt.Const(unchecked((uint)n), 32);
        static readonly Val Zero = W(0), One = W(1);
        Val V(string name) => s.Fresh("search_" + name, 32);
        Cond Eq(Val a, Val b) => s.Compare("=", a, b);
        Cond Lt(Val a, Val b) => s.Compare("bvslt", a, b);
        Cond Le(Val a, Val b) => s.Compare("bvsle", a, b);
        Cond And(Cond a, Cond b) => s.And(a, b);
        Cond Same(Cond a, Cond b) => Eq(s.FromCond(a), s.FromCond(b));
        Cond In(Val x, Val lo, Val hi) => And(Le(lo, x), Le(x, hi));
        Val Plus(Val a, Val b) => s.Binary("bvadd", a, b);
        Val Minus(Val a, Val b) => s.Binary("bvsub", a, b);
        Val Inc(Val a) => Plus(a, One);
        Val Dec(Val a) => Minus(a, One);
        void Check(Cond path, Cond property, string why) =>
            proof.Oblige(state.Fork(plan.Loop, path), property, "backtracking induction: " + why, plan.Worker, plan.Loop);

        Val Scalar(MethodRef method, Cond path, params Val[] args)
        {
            Val value = Zero;
            var covered = Cond.False;
            foreach (var ret in proof.Run(method, args, [], path, state.Mem,
                         checks: BodyChecks.NoThrow | BodyChecks.NoOverflow))
            {
                if (ret.Value is not { Width: 32 } v) throw new Unsupported("expected a scalar helper result");
                value = s.Ite(ret.Path, v, value);
                covered = s.Or(covered, ret.Path);
            }
            Check(path, covered, "missing helper return");
            return value;
        }

        // At depth i every earlier slot belongs to the caller. The base
        // case copies the whole prefix once. A child may replace all
        // slots from i+1 onward without changing this branch's letter.
        public void Spellings()
        {
            var n = V("length");
            var input = In(n, Zero, W(4));
            proof._bodyPaths.Add(input);
            var i = V("position");
            var visit = And(input, And(Lt(Zero, n), In(i, Zero, n)));
            var step = And(visit, Lt(i, n));
            Check(step, And(In(Inc(i), One, n), Eq(Minus(n, Inc(i)), Dec(Minus(n, i)))),
                "unsafe buffer index or nondecreasing suffix");
            Check(And(visit, Eq(i, n)), Eq(Minus(n, i), Zero), "incomplete spelling");
            if (plan.First != 0) throw new Unsupported("expected zero-based keypad choices");

            string[] keys = ["abc", "def", "ghi", "jkl", "mno", "pqrs", "tuv", "wxyz"];
            var key = V("key");
            var legal = In(key, W('2'), W('9'));
            var width = Scalar(plan.Guard, legal, key);
            var choice = V("choice");
            var branch = And(legal, In(choice, Zero, Dec(width)));
            var letter = Scalar(plan.Letter!, branch, key, choice);
            for (int k = 0; k < keys.Length; k++)
            {
                var atKey = Eq(key, W('2' + k));
                Check(atKey, Eq(width, W(keys[k].Length)), "wrong number of keypad branches");
                for (int j = 0; j < keys[k].Length; j++)
                    Check(And(atKey, Eq(choice, W(j))), Eq(letter, W(keys[k][j])), "wrong letter at a keypad choice");
            }

            // A child enumerates the same ordered suffix product for each
            // choice. Its ranks form one block of size b. Consecutive
            // blocks abut, start at zero and end at width*b (at most 256).
            var b = V("suffix_count");
            var rank = V("suffix_rank");
            // The terminal suffix has one empty spelling. Bound each
            // level using the previous level's capacity, starting at one.
            for (int depth = 0, capacity = 1; depth < 4; depth++, capacity *= 4)
                Check(And(legal, In(b, One, W(capacity))),
                    In(s.Binary("bvmul", width, b), One, W(capacity * 4)), "spelling count overflow");
            var block = And(branch, In(b, One, W(64)));
            Val Offset(Val j) => s.Binary("bvmul", j, b);
            Check(block, And(In(Inc(choice), One, width), Eq(Plus(Offset(choice), b), Offset(Inc(choice)))),
                "gap between spelling blocks");
            var row = Plus(Offset(choice), rank);
            Check(And(block, In(rank, Zero, Dec(b))),
                And(In(row, Offset(choice), Dec(Offset(Inc(choice)))), Lt(row, W(256))),
                "spelling rank outside its branch");
        }

        public void Subsets()
        {
            var k = V("size");
            var n = V("target");
            var input = And(In(k, W(2), W(9)), In(n, One, W(60)));
            proof._bodyPaths.Add(input);
            if (plan.First is < 1 or > 10) throw new Unsupported("initial digit outside the scan domain");

            var first = V("first");
            var left = V("left");
            var sum = V("sum");
            var visit = And(input, And(In(first, One, W(10)), And(In(left, Zero, k), In(sum, Zero, n))));
            var step = And(visit, Lt(Zero, left));
            var d = V("digit");
            var scan = And(step, In(d, first, W(10)));
            var take = s.NonZero(Scalar(plan.Guard, scan, d, left, sum));
            var next = Inc(d);
            var remaining = Minus(sum, d);
            var slot = Minus(k, left);
            var child = And(scan, take);
            Check(child, And(In(d, first, W(9)), And(In(next, Inc(first), W(10)),
                And(In(Dec(left), Zero, Dec(k)), In(remaining, Zero, sum)))), "unsafe choice or remaining budget");
            Check(child, And(In(slot, Zero, Dec(k)), Eq(Minus(k, Dec(left)), Inc(slot))),
                "child overwrites the prefix");
            Check(child, Eq(Plus(remaining, d), sum), "lost digit in the sum");

            // Arbitrary subset of 1..9. Split at the smallest member.
            // Membership is independent for each digit. No branch can
            // produce a smaller member later because it recurs from d+1.
            Val count = Zero, total = Zero, least = W(10), second = W(10);
            var containsDigit = Cond.False;
            for (int j = 9; j >= 1; j--)
            {
                var has = s.NonZero(V("member_" + j));
                containsDigit = s.Or(containsDigit, And(has, Eq(d, W(j))));
                second = s.Ite(has, least, second);
                least = s.Ite(has, W(j), least);
                count = Plus(count, s.FromCond(has));
                total = Plus(total, s.Ite(has, W(j), Zero));
            }
            Check(And(input, And(Eq(count, k), Eq(total, n))), Le(W(plan.First), least),
                "the first candidate skips a required subset");
            var matches = And(Le(first, least), And(Eq(left, count), Eq(sum, total)));
            Check(And(visit, Eq(left, Zero)), Same(matches, And(Eq(count, Zero), Eq(sum, Zero))),
                "invalid empty suffix");
            // Every guard up to and including the required digit must
            // succeed. The loop visits each such digit exactly once.
            Check(And(scan, And(matches, Le(d, least))), take, "pruning loses a feasible subset");
            // Remove d from the requested set. If d was a later member,
            // its smaller predecessor is still needed and cannot be
            // selected by this child. This proves both directions of
            // the recurrence, including disjointness between siblings.
            var tailFirst = s.Ite(Eq(d, least), second, least);
            var fromChild = And(containsDigit, And(Le(next, tailFirst),
                And(Eq(Dec(count), Dec(left)), Eq(Minus(total, d), remaining))));
            Check(child, Same(fromChild, And(matches, Eq(d, least))),
                "a child produces a wrong subset or misses its unique suffix");
        }
    }
}
