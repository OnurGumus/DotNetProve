using System.Collections.Immutable;
using System.Reflection.Metadata;

sealed partial class Proof
{
    // Arithmetic shared by the three ordered selection rules. The reader
    // checks every load, update and branch before these inductions apply.
    sealed class SelectionProof(Proof proof, MethodRef method, int limit, int bound)
    {
        readonly State state = new() { Path = Cond.True, Stack = [], Mem = ImmutableDictionary<int, string>.Empty };
        readonly Smt smt = proof._s;
        int pc;
        void Check(Cond path, Cond property, string why) =>
            proof.Oblige(state.Fork(pc, path), property, "selection induction: " + why, method, pc);
        static Val W(int n) => Smt.Const(unchecked((uint)n), 32);
        static Val Wide(long n) => Smt.Const((ulong)n, 64);
        static readonly Val Zero = W(0), One = W(1);
        Val V(string name, int width = 32) => smt.Fresh("selection_" + name, width);
        Cond Eq(Val a, Val b) => smt.Compare("=", a, b);
        Cond Lt(Val a, Val b) => smt.Compare("bvslt", a, b);
        Cond Le(Val a, Val b) => smt.Compare("bvsle", a, b);
        Cond And(Cond a, Cond b) => smt.And(a, b);
        Cond Or(Cond a, Cond b) => smt.Or(a, b);
        Cond Not(Cond a) => smt.Not(a);
        Cond Same(Cond a, Cond b) => Eq(smt.FromCond(a), smt.FromCond(b));
        Cond In(Val x, Val lo, Val hi) => And(Le(lo, x), Le(x, hi));
        Val Add(Val a, Val b) => smt.Binary("bvadd", a, b);
        Val Sub(Val a, Val b) => smt.Binary("bvsub", a, b);
        Val Min(Val a, Val b) => smt.Ite(Lt(a, b), a, b);
        Val Max(Val a, Val b) => smt.Ite(Lt(a, b), b, a);
        Val Inc(Val a) => Add(a, One);
        Val Dec(Val a) => Sub(a, One);
        void Refute(string why) => proof.Oblige(state, Cond.False, why, method, pc);

        public void Suggestions((int Pc, int Take) plan)
        {
            pc = plan.Pc;
            var n = V("products");
            var input = In(n, One, W(limit));
            proof._bodyPaths.Add(input);
            if (plan.Take != 3)
            {
                if (limit < 4 || plan.Take is < 0 or > 100000)
                    throw new Unsupported("unverified suggestion count within the supplied bounds");
                Refute("wrong first row for [aa, ab, ac, ad] and word a");
                return;
            }
            // Before character i, [left,right) contains exactly the
            // products matching the previous i characters. Outside it
            // a mismatch persists. An endpoint with length i has no
            // next character and the short-circuit guard prevents a read.
            var i = V("prefix");
            var len = V("length");
            var word = V("word_length");
            var prefix = And(In(word, One, W(bound)), In(i, Zero, Dec(word)));
            Check(prefix, In(Inc(i), One, word), "wrong prefix count");
            Check(And(prefix, Le(i, len)), Same(Lt(i, len), Le(Inc(i), len)), "read past product end");

            var left = V("left");
            var right = V("right");
            var k = V("index");
            var range = And(input, And(In(left, Zero, n), In(right, left, n)));
            var nonempty = And(range, Lt(left, right));
            Cond Inside(Val a, Val b) => And(Le(a, k), Lt(k, b));
            foreach (bool front in new[] { true, false })
            {
                var removed = front ? left : Dec(right);
                var lo = front ? Inc(left) : left;
                var hi = front ? right : Dec(right);
                Check(nonempty, And(In(removed, Zero, Dec(n)), And(Le(lo, hi),
                    Eq(Sub(hi, lo), Dec(Sub(right, left))))), "unsafe endpoint trim");
                Check(And(nonempty, Not(Eq(k, removed))), Same(Inside(left, right), Inside(lo, hi)),
                    "trim changed membership outside the rejected product");
            }
            // Ordinal order among equal prefixes orders their next code
            // units, with end of string before every character.
            var low = V("first_key");
            var mid = V("middle_key");
            var high = V("last_key");
            var target = V("target_key");
            Check(And(In(mid, low, high), And(Eq(low, target), Eq(high, target))),
                Eq(mid, target), "nonmatching interior product");
            var end = Min(Add(left, W(plan.Take)), right);
            Check(range, In(end, left, right), "row end outside matches");
            var rank = Sub(k, left);
            Check(And(range, In(k, Zero, Dec(n))),
                Same(Inside(left, end), And(Inside(left, right), Lt(rank, W(3)))), "wrong suggestion ranks");
            Check(And(range, Inside(left, end)), And(Eq(Add(left, rank), k),
                And(Le(Inc(k), end), Eq(Sub(Inc(k), left), Inc(rank)))), "out of order row append");
        }

        public void Score((int Pc, ILOpCode Score) plan)
        {
            pc = plan.Pc;
            var n = V("length");
            var k = V("k");
            var input = And(In(n, One, W(limit)), In(k, One, n));
            proof._bodyPaths.Add(input);
            if (plan.Score != ILOpCode.Mul)
            {
                Refute("wrong score for values [1], weights [1], k = 1");
                return;
            }
            // Reverse traversal of the sorted paired copies visits
            // every index once. A heap of min(seen,k) elements retains
            // a top-k multiset. Only the new value can displace its minimum.
            var seen = V("seen");
            var step = And(input, In(seen, Zero, Dec(n)));
            var index = Dec(Sub(n, seen));
            var count = Inc(Min(seen, k));
            var trim = Lt(k, count);
            var kept = smt.Ite(trim, Dec(count), count);
            Check(step, And(In(index, Zero, Dec(n)), Eq(Dec(index), Dec(Sub(n, Inc(seen))))), "sorted scan index");
            Check(step, And(Eq(kept, Min(Inc(seen), k)), Same(Eq(kept, k), Le(k, Inc(seen)))),
                "wrong heap size or scoring guard");
            var old = V("old_min");
            var x = V("incoming");
            var y = V("retained");
            var lost = V("discarded");
            var partition = And(And(In(lost, Zero, old), In(y, old, W(bound))), In(x, Zero, W(bound)));
            var removed = Min(old, x);
            var floor = Max(old, x);
            Check(partition, And(And(Le(removed, y), Le(lost, y)), And(Le(lost, floor), Le(removed, floor))),
                "a discard outranks a retained value");
            // A full top-k sum dominates any other k-subset by pairing
            // each omitted choice with a distinct retained replacement.
            long maximum = (long)limit * bound;
            var sum = V("sum", 64);
            Val Extend(Val a) => smt.Resize(a, 64, false);
            var append = Add(sum, Extend(x));
            var add = And(In(sum, Wide(0), Wide(maximum - bound)), In(x, Zero, W(bound)));
            Check(add, In(append, sum, Wide(maximum)), "sum overflow");
            var eviction = And(add, And(In(old, Zero, W(bound)), Le(Extend(old), sum)));
            var next = Sub(append, Extend(removed));
            Check(eviction, And(In(next, sum, append), Eq(Add(next, Extend(removed)), append)),
                "wrong sum after removal");
            var alternative = V("alternative");
            Check(And(eviction, In(alternative, removed, W(bound))),
                Le(Sub(append, Extend(alternative)), next), "evicting another value improves the sum");

            // At threshold t all retained weights are >= t. At the last
            // member of any competing subset its minimum is exactly t.
            // Let S be the retained sum, U a competing sum at its
            // last member, t the threshold and m the retained minimum
            // weight. Expand the two product gaps before bit-blasting:
            // S*m - S*t = S*(m-t), S*t - U*t = (S-U)*t.
            // The independent factor bounds also guarantee the Int64
            // products and additions here fit (34 + 17 bits at most).
            var threshold = V("threshold");
            var minimum = V("minimum");
            var competing = V("competing", 64);
            var factors = And(In(sum, Wide(0), Wide(maximum)), In(threshold, Zero, W(bound)));
            var witness = And(factors, And(In(minimum, threshold, W(bound)), In(competing, Wide(0), sum)));
            Check(witness, And(In(Sub(minimum, threshold), Zero, W(bound)),
                In(Sub(sum, competing), Wide(0), Wide(maximum))), "negative product gap factor");

            // All four products use these same rectangular bounds.
            // Compute their largest possible magnitude in checked host
            // arithmetic. Use arbitrary products in that interval to
            // prove both gap additions, without bit-blasting multipliers.
            var cap = Wide(checked(maximum * bound));
            var score = V("score", 64);
            var gap = V("product_gap", 64);
            var products = And(In(score, Wide(0), cap), In(gap, Wide(0), cap));
            Check(products, Le(score, Add(score, gap)), "score decreased after improving a factor");
            var best = V("best", 64);
            var record = Max(best, score);
            Check(In(score, Wide(0), cap), And(And(Le(best, record), Le(score, record)),
                Or(Eq(record, best), Eq(record, score))), "score record lost the optimum");
        }

        public void Hiring((int Pc, bool Inclusive, bool TiesLeft) plan)
        {
            pc = plan.Pc;
            var n = V("length");
            var k = V("hires");
            var width = V("candidates");
            var input = And(In(n, One, W(limit)), And(In(k, One, n), In(width, One, n)));
            proof._bodyPaths.Add(input);
            if (!plan.Inclusive) { Refute("no eligible worker for costs [1], k = candidates = 1"); return; }
            if (!plan.TiesLeft)
            {
                if (limit < 4 || bound < 2) throw new Unsupported("unverified tie rule within the supplied bounds");
                Refute("wrong total for costs [2,1,2,2], k = 2, candidates = 1");
                return;
            }
            var round = V("round");
            var lo = V("lo");
            var hi = V("hi");
            var left = V("left");
            var right = V("right");
            var unseen = Sub(Inc(hi), lo);
            var scan = And(input, And(In(round, Zero, Dec(k)), And(In(lo, Zero, n), In(Inc(hi), lo, n))));
            var live = Sub(n, round);
            var partition = And(scan, And(And(In(left, Zero, width), In(right, Zero, width)),
                Eq(Add(Add(left, right), unseen), live)));
            var index = V("index");
            // The live order is left heap, unseen interval, right heap.
            // Each push moves one boundary across exactly one new index.
            foreach (bool front in new[] { true, false })
            {
                var sideCount = front ? left : right;
                var push = And(partition, And(Lt(sideCount, width), Le(lo, hi)));
                var chosen = front ? lo : hi;
                var start = front ? Inc(lo) : lo;
                var end = front ? hi : Dec(hi);
                Check(push, And(In(chosen, Zero, Dec(n)), And(Le(Inc(sideCount), width),
                    Eq(Sub(Inc(end), start), Dec(unseen)))), "invalid window refill");
                Check(push, Same(In(index, start, end), And(In(index, lo, hi), Not(Eq(index, chosen)))),
                    "refill skipped or duplicated a worker");
            }
            // Both fills finished. Either both heaps are full, or their
            // union contains every remaining worker, even under overlap.
            var ready = And(partition, Or(Eq(unseen, Zero), And(Eq(left, width), Eq(right, width))));
            // For an arbitrary live position, being in either heap
            // is equivalent to being in one of the two candidate windows.
            var rank = V("rank");
            var size = Add(Add(left, unseen), right);
            var inside = And(And(In(left, Zero, width), In(right, Zero, width)),
                And(In(width, One, W(limit)), In(unseen, Zero, W(limit))));
            var full = Or(Eq(unseen, Zero), And(Eq(left, width), Eq(right, width)));
            Check(And(inside, And(full, In(rank, Zero, Dec(size)))),
                Same(Or(Lt(rank, left), Le(Add(left, unseen), rank)),
                    Or(Lt(rank, width), Le(Sub(size, width), rank))), "wrong candidate windows");
            var available = Or(Lt(Zero, left), Lt(Zero, right));
            Check(ready, available, "no candidate for a required hire");
            var queues = And(And(In(left, Zero, W(limit)), In(right, Zero, W(limit))), available);
            var a = V("left_price");
            var b = V("right_price");
            var x = V("left_index");
            var y = V("right_index");
            var pick = Or(Eq(right, Zero), And(Lt(Zero, left), Le(a, b)));
            var nextLeft = smt.Ite(pick, Dec(left), left);
            var nextRight = smt.Ite(pick, right, Dec(right));
            Check(queues, And(And(In(nextLeft, Zero, left), In(nextRight, Zero, right)),
                Eq(Add(nextLeft, nextRight), Dec(Add(left, right)))), "invalid hire or live count");
            Check(scan, Eq(Dec(live), Sub(n, Inc(round))), "incorrect remaining hires");
            Cond Before(Val cost, Val seat, Val price, Val worker) =>
                Or(Lt(cost, price), And(Eq(cost, price), Le(seat, worker)));
            var both = And(And(Lt(Zero, left), Lt(Zero, right)), Lt(x, y));
            var price = V("candidate");
            var minimal = Or(Before(a, x, price, index), Before(b, y, price, index));
            Check(And(both, minimal), Before(smt.Ite(pick, a, b), smt.Ite(pick, x, y), price, index),
                "cheaper candidate or earlier tie overlooked");
            long max = (long)limit * bound;
            var total = V("total", 64);
            var cost = V("price", 64);
            Check(And(In(total, Wide(0), Wide(max - bound)), In(cost, Wide(1), Wide(bound))),
                In(Add(total, cost), total, Wide(max)), "total cost overflow");
        }
    }
}
