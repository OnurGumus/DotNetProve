using System.Collections.Immutable;
using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // Each original region stands for a disjoint, nonempty set of
        // nodes. Only the shape-specific proof can establish this initial
        // decomposition. Results may rearrange or discard nodes, never
        // borrow nodes outside the supplied regions. A verified allocation
        // introduces a disjoint region with no original input footprint.
        abstract record HeapSummary;
        sealed record Region(ImmutableHashSet<Val> Origins, HeapSummary Summary, bool Result, bool Nullable);

        // Immutable so paths can share a snapshot until one takes a call.
        // A handle is a name for a region, not the address of its head.
        // Retain the provenance of old handles for comparisons via aliases.
        sealed class HeapFrame
        {
            readonly ImmutableDictionary<Val, Region> history;
            readonly int originalCount;
            public ImmutableDictionary<Val, Region> Live { get; }

            HeapFrame(ImmutableDictionary<Val, Region> live, ImmutableDictionary<Val, Region> history, int count)
            {
                Live = live;
                this.history = history;
                originalCount = count;
            }

            public static HeapFrame Start<T>(Dictionary<Val, T> inputs, int retained = 0) where T : HeapSummary
            {
                var regions = inputs.ToImmutableDictionary(p => p.Key,
                    p => new Region([p.Key], p.Value, false, false));
                return new(regions, regions, inputs.Count + retained);
            }

            public bool Stale(Val id) => history.ContainsKey(id) && !Live.ContainsKey(id);
            public bool IsResult(Val id) => history.GetValueOrDefault(id)?.Result == true;
            public HeapSummary? Summary(Val id) => Live.GetValueOrDefault(id)?.Summary;
            public bool CoversInput(Val id) =>
                Live.TryGetValue(id, out var region) && region.Origins.Count == originalCount;

            // A contract preserving the root identity and all nodes
            // updates the summary in place. Every alias still names the
            // same region, including a saved reference used by a later call.
            public HeapFrame? Transform<T>(Val id, Func<T, T> apply) where T : HeapSummary
            {
                if (id == Nil) return originalCount > 0 ? this : null;
                if (!Live.TryGetValue(id, out var part) || part.Origins.Count >= originalCount ||
                    part.Summary is not T input) return null;
                var updated = part with { Summary = apply(input) };
                return new(Live.SetItem(id, updated), history.SetItem(id, updated), originalCount);
            }

            // Consume only live, distinct inputs. Reusing a previous
            // result carries its entire original footprint, so folding a
            // whole input into one handle cannot fake a decrease in size.
            public HeapFrame? Transfer(IEnumerable<Val> inputs, HeapSummary? summary,
                bool recursive, bool nullable, out Val result)
            {
                result = Nil;
                var live = Live;
                var origins = ImmutableHashSet<Val>.Empty;
                foreach (var id in inputs)
                {
                    if (!live.TryGetValue(id, out var region)) return null;
                    origins = origins.Union(region.Origins);
                    live = live.Remove(id);
                }
                if (recursive && origins.Count >= originalCount) return null;
                if (origins.IsEmpty) return summary == null ? this : null;
                if (summary == null) return null;
                // Original IDs are small positive integers. Keep the
                // result namespace distinct, even across successive calls.
                result = Id(ulong.MaxValue - (ulong)history.Count);
                var output = new Region(origins, summary, true, nullable);
                return new(live.Add(result, output), history.Add(result, output), originalCount);
            }

            // A fresh region carries no evidence of a smaller input. The
            // insertion rule permits recursive calls only on original children.
            public HeapFrame Fresh(HeapSummary summary, out Val id)
            {
                id = Id(ulong.MaxValue - (ulong)history.Count);
                var region = new Region([], summary, true, false);
                return new(Live.Add(id, region), history.Add(id, region), originalCount);
            }

            public void CheckBranch(ILOpCode op, List<Val> stack)
            {
                int n = op switch
                {
                    Br or Br_s => 0,
                    Brtrue or Brtrue_s or Brfalse or Brfalse_s => 1,
                    _ => 2
                };
                if (n == 0 || stack.Count < n) return;
                var a = history.GetValueOrDefault(stack[^1]);
                var b = n == 2 ? history.GetValueOrDefault(stack[^2]) : null;
                if (a?.Nullable == true || b?.Nullable == true)
                    throw new Unsupported("identity test on a possibly empty recursive result");
                if (a == null || b == null || stack[^1] == stack[^2]) return;
                if ((a.Result || b.Result) && a.Origins.Overlaps(b.Origins))
                    throw new Unsupported("comparing the returned head with a member of the recursive input");
            }
        }

        // Never continue on the strength of an unproved precondition.
        // A failed induction check stays unresolved in the solver report.
        void RequireStep(Path st, Cond condition, int at, string reason)
        {
            Check(st.Guard, condition, at, reason);
            st.Guard = S.And(st.Guard, condition);
        }

        void ApplySummary(Path st, IEnumerable<Val> inputs, HeapSummary? summary,
            int at, string reason, bool recursiveCall = true, bool nullable = false)
        {
            var next = st.Frame!.Transfer(inputs, summary, recursiveCall, nullable, out var result);
            if (next == null)
            {
                RequireStep(st, Cond.False, at, reason);
                return;
            }
            st.Frame = next;
            st.Stack.Add(result);
        }
    }
}
