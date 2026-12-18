using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // Boolean observations on one read-only successor relation. Cut
        // the CFG at the loop test so short-circuit guards, comparisons,
        // field reads and early returns all run through the IL interpreter.
        void ReadWalk()
        {
            if (code.Any(x => x.Code is Stfld or ILOpCode.Call or Callvirt))
                throw new Unsupported("node predicates require a read-only pointer walk");
            ReadLoopCut();
        }

        void ReadLoopCut()
        {
            var back = code.FindAll(x => x.Code.IsBranch() && x.Target <= x.Pc);
            if (back.Count == 0) return;
            if (back.Count != 1) throw Bad(0);
            header = code.FindIndex(x => x.Pc == back[0].Target);
            condition = code.IndexOf(back[0]);
            if (header < 0) throw Bad(0);
            test = header > 0 && code[header - 1].Code is Br or Br_s
                ? code.FindIndex(x => x.Pc == code[header - 1].Target)
                : header;
            if (test < header || test > condition) throw Bad(0);
        }

        List<Path> WalkBlock(Path path, int start, Func<Path, Instruction, bool>? extend = null) => header < 0
            ? Run(path, start, code.Count, true, extend)
            : Run(path, start, code.Count, null, extend, cut: test);

        List<Path> WalkEntry(Path initial, Func<Path, Instruction, bool>? extend = null) =>
            header >= 0 && test == 0 ? [initial] : WalkBlock(initial, 0, extend);

        void Answer(Path path, bool expected, bool exact = false)
        {
            if (path.Result is not { Width: 32 } result) throw Bad(path.ReturnedAt);
            var yes = S.NonZero(result);
            Check(path.Guard, expected ? yes : S.Not(yes), path.ReturnedAt, "wrong Boolean result", exact);
        }

        // Concrete runs serve two purposes: report small witnesses and
        // propose the distance advanced by each reference in one step.
        // The unbounded check below must validate each proposed stride.
        readonly Dictionary<int, int> strides = [];
        int longest, lag;
        static void ObserveRemaining(Path path, int size, Dictionary<int, int> lengths)
        {
            foreach (var (slot, id) in path.Slots)
            {
                if (id.K is not ulong index) continue;
                int available = index == 0 ? 0 : size - (int)index + 1;
                lengths[slot] = Math.Min(lengths.GetValueOrDefault(slot, int.MaxValue), available);
            }
        }

        void SampleWalk(int prefix, int period, bool negate, bool infer, Val? expectedNode = null,
            Dictionary<int, int>? remaining = null)
        {
            int count = prefix + period;
            example = period == 0 ? $"chain of length {prefix}" : $"prefix {prefix}, cycle length {period}";
            Val Read(Val id) => id.K != (uint)count ? Inc(id) : period == 0 ? Nil : Id((uint)prefix + 1);
            var initial = new Path(Cond.True, new(S, Read)) { Slots = new() { [Input] = count == 0 ? Nil : Id(1) } };
            var seen = new HashSet<string>();
            var paths = WalkEntry(initial);
            for (int k = 0; k <= 2 * count + 2 && paths is [var current]; k++)
            {
                if (current.Result != null)
                {
                    // On a ring, guess the exit iteration relative to
                    // a full rotation. The initial test is iteration zero.
                    if (prefix == 0 && period > 0 && k > longest)
                    {
                        longest = k;
                        lag = (period - (k - 1) % period) % period;
                    }
                    if (expectedNode != null)
                        Check(current.Guard, Eq(current.Result, expectedNode), current.ReturnedAt, "wrong node identity");
                    else Answer(current, (period == 0) != negate);
                    return;
                }
                if (current.Slots.Values.Any(v => v.K == null)) return;
                if (k > 0 && remaining != null) ObserveRemaining(current, count, remaining);
                string state = string.Join(",", current.Slots.OrderBy(p => p.Key).Select(p => $"{p.Key}={p.Value.K}"));
                if (!seen.Add(state))
                {
                    Check(current.Guard, Cond.False, test, "repeats a loop state without terminating");
                    return;
                }
                var before = current.Copy(current.Guard);
                paths = WalkBlock(current, test);
                if (!infer) continue;
                if (paths is [{ Result: null } next]) InferStrides(before, next);
                return;
            }
        }

        void InferStrides(Path before, Path next)
        {
            foreach (var (slot, old) in before.Slots)
                if (old.K > 0 && next.Get(slot).K is ulong id && id >= old.K)
                    strides[slot] = (int)(id - old.K.Value);
        }

        public void VerifyWalk(bool negate)
        {
            booleanQuery = true;
            ReadWalk();
            for (int size = 0; size <= 6; size++)
            for (int prefix = size; prefix >= 0; prefix--)
            {
                SampleWalk(prefix, size - prefix, negate, false);
                if (failed) return;
            }
            // Enough nodes to keep all the first iteration's reads
            // distinct, even if every instruction follows a link.
            if (header >= 0) SampleWalk(2 * code.Count + 1, 0, negate, true);
            if (failed) return;
            example = null;
            nullId = Identity("0");
            proof._inputs.Add(("in_prefixLength", new Slot(64, 64, false), 64));
            S.Defs.Append("(declare-const in_prefixLength Int)\n(declare-const walk_step Int)\n" +
                "(declare-const walk_multiple Int)\n(declare-fun orbit (Int) Int)\n");
            VerifyDistances(false, null, (path, exact) => Answer(path, !negate, exact));
            VerifyDistances(true, null, (path, exact) => Answer(path, negate, exact));
        }

        // Every finite successor graph reachable from a single root is
        // either a null-terminated chain or a prefix followed by a cycle.
        // Distance is an unbounded mathematical count of followed links.
        readonly record struct Distance(int Stride, int Offset);

        void VerifyDistances(bool cyclic, Func<Path, Instruction, bool>? extend, Action<Path, bool> onReturn,
            bool boundCursors = false, IReadOnlyDictionary<int, int>? liveLengths = null)
        {
            const string prefix = "in_prefixLength", iteration = "walk_step", multiple = "walk_multiple";
            var domain = S.Name($"(>= {prefix} 0)");
            if (cyclic) domain = S.And(domain, S.Name($"(> {multiple} (+ {prefix} {lag}))"));
            proof._bodyPaths.Add(domain);
            string bound = cyclic ? $"(- {multiple} {lag})" : prefix;
            var positions = new Dictionary<Val, Distance>(ReferenceEqualityComparer.Instance);

            Val At(Distance position)
            {
                var (stride, offset) = position;
                string distance = S.Term("Int", $"(+ (* {stride} {iteration}) {offset})");
                string id;
                if (!cyclic)
                    id = $"(ite (< {distance} {prefix}) (+ {distance} 1) 0)";
                else
                {
                    // For any actual period p, choose a positive multiple M
                    // of p larger than prefix + lag. At step M-lag, s*t+b
                    // is congruent to b-s*lag modulo p. Only reduce positions that
                    // have entered the cycle. The arbitrary function includes
                    // the true map orbit(x) = (x-prefix) mod p, also for
                    // negative keys. Other maps merely add proof obligations.
                    string key = $"(ite (= {iteration} {bound}) (- {offset} (* {stride} {lag})) {distance})";
                    id = $"(ite (< {distance} {prefix}) (+ {distance} 1) (+ {prefix} 1 (abs (orbit {key}))))";
                }
                var value = Identity(id);
                positions.Add(value, position);
                return value;
            }
            Val Read(Val value)
            {
                if (value == nullId) return nullId; // Run already checked the dereference.
                if (!positions.TryGetValue(value, out var d)) throw Bad(0);
                return At(d with { Offset = d.Offset + 1 });
            }
            var input = new Path(domain, new(S, Read)) { Slots = new() { [Input] = At(new(0, 0)) } };
            foreach (var entry in WalkEntry(input, extend))
            {
                if (entry.Result != null)
                {
                    // Before the first cut a finite chain is represented
                    // exactly, so a failure gives a concrete input length.
                    onReturn(entry, !cyclic);
                    continue;
                }
                // Entry values have stride zero. Replacing each initial
                // offset b by s*t+b therefore agrees exactly at step zero.
                var within = S.Name($"(and (>= {iteration} 0) (<= {iteration} {bound}))");
                var head = entry.Copy(S.And(entry.Guard, within));
                var next = new Dictionary<int, Val>();
                var nextBounds = Cond.True;
                foreach (var (slot, initial) in entry.Slots)
                {
                    if (initial == nullId)
                    {
                        next[slot] = nullId;
                        continue;
                    }
                    if (!positions.TryGetValue(initial, out var origin)) throw Bad(test);
                    int stride = strides.GetValueOrDefault(slot);
                    // Several distances past the end all map to null.
                    // Keep the actual distance when a later write needs
                    // to distinguish the last node from an overshoot.
                    // The initial test can see an empty input even if
                    // every completed step leaves a live cursor. At t=0
                    // only entry facts apply. Prove the stronger bound
                    // on every back edge, including the first.
                    int live = liveLengths?.GetValueOrDefault(slot) ?? 0;
                    if (boundCursors && stride > 0 || live > 0)
                    {
                        int required = origin.Offset + live;
                        Cond Fits(int offset) => S.Name($"(<= (+ (* {stride} {iteration}) {offset}) {prefix})");
                        head.Guard = S.And(head.Guard, S.Or(S.Name($"(= {iteration} 0)"), Fits(required)));
                        nextBounds = S.And(nextBounds, Fits(required + stride));
                    }
                    head.Slots[slot] = At(new(stride, origin.Offset));
                    next[slot] = At(new(stride, origin.Offset + stride));
                }
                foreach (var after in WalkBlock(head, test, extend))
                {
                    if (after.Result != null)
                    {
                        onReturn(after, false);
                        continue;
                    }
                    Check(after.Guard, S.Name($"(< {iteration} {bound})"), test, "walk may exceed its progress bound");
                    Check(after.Guard, nextBounds, test, "cursor may advance beyond the end");
                    foreach (var (slot, value) in next)
                        Check(after.Guard, Eq(after.Get(slot), value), test, "cursor distance is not preserved");
                }
            }
        }
    }
}
