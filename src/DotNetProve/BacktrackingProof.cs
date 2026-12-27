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
            proof.Oblige(state.Fork(plan.Loop, path), property, "backtracking: " + why, plan.Worker, plan.Loop);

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

            // A path through the recursive scan is a sequence of decisions:
            // enter the child for d, or resume the caller at d+1. Both
            // advance exactly one digit. Use independent bits for all nine
            // decisions so every possible prefix is checked, including
            // prefixes of unsuccessful searches.
            var member = new Cond[10];
            Val count = Zero, total = Zero;
            for (int digit = 1; digit <= 9; digit++)
            {
                member[digit] = s.NonZero(V("member_" + digit));
                count = Plus(count, s.FromCond(member[digit]));
                total = Plus(total, s.Ite(member[digit], W(digit), Zero));
            }
            var required = And(input, And(Eq(count, k), Eq(total, n)));
            var path = input;
            Val left = k, sum = n, used = Zero, emittedSum = Zero;
            for (int digit = 1; digit <= 9; digit++)
            {
                var d = W(digit);
                var choose = member[digit];
                if (digit < plan.First)
                {
                    Check(required, s.Not(choose), "the first candidate skips a required subset");
                    continue;
                }

                // The base case emits exactly the selected prefix when
                // both budgets are exhausted. No guard runs at a leaf.
                var scan = And(path, Lt(Zero, left));
                var take = s.NonZero(Scalar(plan.Guard, scan, d, left, sum));
                Check(And(scan, required), take, "pruning loses a feasible subset");
                path = And(scan, take);
                var child = And(path, choose);
                Check(child, And(Eq(Minus(k, left), used), In(used, Zero, Dec(k))),
                    "child overwrites the prefix");
                left = s.Ite(choose, Dec(left), left);
                sum = s.Ite(choose, Minus(sum, d), sum);
                used = Plus(used, s.FromCond(choose));
                emittedSum = Plus(emittedSum, s.Ite(choose, d, Zero));
                Check(And(child, Eq(left, Zero)), And(Eq(used, k), Same(Eq(sum, Zero), Eq(emittedSum, n))),
                    "invalid completed subset");
            }

            // A still active loop must stop at 10. Each increasing row
            // has exactly one path up to its last choice. Suffix bits
            // after the base case do not represent further calls.
            var last = And(path, Lt(Zero, left));
            var outside = s.NonZero(Scalar(plan.Guard, last, W(10), left, sum));
            // Stepping outside the model can just explore a dead branch.
            // It is not itself evidence that a wrong row was returned.
            proof.Oblige(state.Fork(plan.Loop, last), s.Not(outside),
                "backtracking induction: scan continues beyond digit nine", plan.Worker, plan.Loop);
        }
    }
}
