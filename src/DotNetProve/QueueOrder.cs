sealed partial class Proof
{
    int _orderedSchedules;
    bool _orderedReduction => _orderedSchedules != 0;
    bool _skipQueueOrder;
    public Func<Proof, string>? QueueReplay { private get; set; }

    // Reading a length suggests a repeating schedule. A different
    // reduction may still satisfy the spec using counts alone. Start
    // over without carrying any order facts into the second proof.
    public Proof? RetryQueueCounts() => !_orderedReduction || Refuted ? null : new Proof(world, nativeWidth)
    {
        AliasCase = AliasCase, RecursivePeers = RecursivePeers, _skipQueueOrder = true, PruneCalls = PruneCalls
    };

    // A fresh ticket starts at the input length and advances once per
    // removal pair. A repeating clock instead uses a sliding interval.
    // Both must put the surviving front after every remaining item.
    void OrderedReduction(LoopFacts facts, int a, int b, bool tickets)
    {
        if (facts.Assuming) _orderedSchedules++;
        QueueVersion Read(State st, int id) => _queues[st.Mem[id]];
        var first = Read(facts.Entry, a);
        var second = Read(facts.Entry, b);
        var left = Read(facts.Head, a);
        var right = Read(facts.Head, b);
        Val Add(Val x, Val y) => _s.Binary("bvadd", x, y);
        Val Sub(Val x, Val y) => _s.Binary("bvsub", x, y);
        Cond Lt(Val x, Val y) => _s.Compare("bvult", x, y);
        Cond Eq(Val x, Val y) => _s.Compare("=", x, y);
        void When(Cond test, Cond goal) => facts.Add(_s.Or(_s.Not(test), goal));
        Val At(QueuePrefix p, Val k) => p.At(k).Element;
        Val Front(QueuePrefix p) => At(p, ZeroIndex);
        Val Back(QueuePrefix p) => At(p, Sub(p.Length, OneIndex));
        var period = Add(first.Count, second.Count);
        var x = left.Prefix!;
        var y = right.Prefix!;
        // Lengths fit Int32, so even twice the period fits UInt32.
        var next = Add(period, Sub(period, Add(x.Length, y.Length)));

        // Before the other class first occurs, every index belongs to
        // this class, in order. In particular its entry at rank m-1 is
        // m-1 if the other queue has m entries and starts at or after m.
        Val Start(QueueVersion q) => OrderedHead(q, ScalarSlot("Int32")).Element;
        Cond Leads(QueueVersion other) => _s.And(_s.NonZero(other.Count),
            _s.Not(Lt(Start(other), other.Count)));

        if (facts.Assuming)
        {
            void Ordered(QueuePrefix p, QueuePrefix other, QueueVersion initialOther)
            {
                var front = Front(p);
                var back = Back(p);
                var live = _s.NonZero(p.Length);
                When(live, _s.Not(Lt(back, front)));
                if (tickets)
                    When(live, Lt(back, next));
                else
                {
                    When(live, Lt(Sub(back, front), period));
                    When(_s.And(live, _s.NonZero(other.Length)),
                        _s.Or(Lt(back, Front(other)), Lt(Sub(back, Front(other)), period)));
                }
                facts.Add(facts.All(OneIndex, p.Length, k =>
                    _s.And(Lt(At(p, Sub(k, OneIndex)), At(p, k)), _s.Not(Lt(back, At(p, k))))));

                // All indices before the initial opposite front went
                // into this queue. Supply that cardinality consequence
                // directly instead of asking SMT to count an array.
                var initialFront = Start(initialOther);
                _s.NoteAccess(initialFront.Smt);
                When(_s.NonZero(initialOther.Count), _s.Not(Lt(Sub(period, initialOther.Count), initialFront)));
                // If the first m entries precede the entire other queue,
                // one removal from each side leaves m-1 such entries.
                var ahead = Leads(initialOther);
                When(ahead, _s.Not(Lt(p.Length, other.Length)));
                var last = At(p, Sub(other.Length, OneIndex));
                When(_s.And(ahead, _s.NonZero(other.Length)),
                    _s.And(_s.Not(Lt(last, front)), Lt(last, Front(other))));
            }
            // No time occurs twice. The initial partition is disjoint
            // and the only possible new entry follows both old tails.
            When(_s.And(_s.NonZero(x.Length), _s.NonZero(y.Length)), _s.Not(Eq(Front(x), Front(y))));
            Ordered(x, y, second);
            Ordered(y, x, first);
        }
        else if (facts.BeforeStep != null)
        {
            // The old prefix length still denotes its size before the step.
            // Require one actual removal from each. All surviving items
            // are then strictly later than the earlier of the two fronts.
            var earlier = _s.Ite(Lt(Front(x), Front(y)), Front(x), Front(y));
            void Check(QueueVersion queue)
            {
                var p = queue.Prefix!;
                facts.Add(_s.NonZero(p.Length));
                facts.Add(Eq(p.Count, Sub(p.Length, OneIndex)));
                // Exactly one new live item, in the queue of the earlier
                // front. In particular this preserves any initial lead.
                facts.Add(Eq(queue.Count, Add(p.Count, _s.FromCond(Eq(Front(p), earlier)))));
                foreach (var entry in queue.Entries)
                {
                    var time = entry.Element;
                    When(entry.Live, _s.And(Lt(Back(x), time), Lt(Back(y), time)));
                    When(entry.Live, tickets ? _s.Not(Lt(next, time)) : _s.Not(Lt(period, Sub(time, earlier))));
                }
            }
            Check(left);
            Check(right);
        }
    }

    // Two clocks need not assign equal timestamps. Starting from the
    // same classified prefix, the merged word of queue labels is equal.
    // Removing both fronts and appending the earlier label preserves
    // equality of the words. At the first empty queue both counts agree.
    // Only these counts are shared, never the times or the mutable queues.
    readonly Dictionary<PartitionInput, (Func<Val, Val> Yes, Func<Val, Val> No)> _scheduleCounts = new();

    Action<State> ScheduleExit(State entry, int a, int b, PartitionSide side, MethodRef method, int pc)
    {
        Val Count(State st, int id) => _queues[st.Mem[id]].Count;
        var length = _s.Binary("bvadd", Count(entry, a), Count(entry, b));
        if (!_scheduleCounts.TryGetValue(side.Input, out var counts))
        {
            string name = $"schedule{_scheduleCounts.Count}";
            counts = (QueueIndexMap(name + "_yes"), QueueIndexMap(name + "_no"));
            _scheduleCounts.Add(side.Input, counts);
        }
        return st =>
        {
            var x = Count(st, a);
            var y = Count(st, b);
            Oblige(st, _s.Not(_s.And(_s.NonZero(x), _s.NonZero(y))),
                "inferred loop invariant fails on exit", method, pc);
            var same = _s.And(_s.Compare("=", side.Positive ? x : y, counts.Yes(length)),
                _s.Compare("=", side.Positive ? y : x, counts.No(length)));
            st.Path = _s.And(st.Path, same);
        };
    }
}
