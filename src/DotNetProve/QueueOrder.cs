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

    // A partitioned schedule is determined by the word of queue labels.
    // Compare a second scan with the word after one step of the first.
    // A candidate cut supplies only an index. The proof must rule out
    // an earlier opposite label and every mismatched successor position.
    readonly List<(SpanV Source, Val Cut)> _scheduleCuts = [];
    sealed record ScheduleWord(PartitionSide Side, Val Length, Val Yes, Val No, Cond Path);
    readonly List<ScheduleWord> _scheduleWords = [];
    int _wordWitness;

    Cond CompareScheduleWords(ScheduleWord word)
    {
        var relation = Cond.True;
        foreach (var other in _scheduleWords)
        {
            if (other.Side.Input == word.Side.Input) continue;
            foreach (var (source, cut) in _scheduleCuts)
            {
                if (source == other.Side.Source) Compare(other, word, cut);
                if (source == word.Side.Source) Compare(word, other, cut);
            }
        }
        _scheduleWords.Add(word);
        return relation;

        void Compare(ScheduleWord full, ScheduleWord rest, Val cut)
        {
            Cond Eq(Val x, Val y) => _s.Compare("=", x, y);
            Cond Lt(Val x, Val y) => _s.Compare("bvult", x, y);
            Val PlusOne(Val x) => _s.Binary("bvadd", x, OneIndex);
            Cond First(Val k) => full.Side.Label(k);
            Cond Same(Cond x, Cond y) => Eq(_s.FromCond(x), _s.FromCond(y));
            var head = First(ZeroIndex);
            var valid = _s.And(_s.And(_s.NonZero(cut), Lt(cut, full.Length)), Eq(full.Length, PlusOne(rest.Length)));
            valid = _s.And(valid, _s.Not(Same(head, First(cut))));
            // All labels before the cut must be the head label.
            var i = _s.Fresh("prefixMismatch" + _wordWitness, 32);
            _s.NoteAccess(i.Smt);
            var earlier = _s.And(Lt(i, cut), _s.Not(Same(head, First(i))));
            // Drop position zero and the cut, then append the head.
            var j = _s.Fresh("orderMismatch" + _wordWitness++, 32);
            var k = PlusOne(j);
            var pos = _s.Ite(Eq(k, rest.Length), ZeroIndex, _s.Ite(Lt(k, cut), k, PlusOne(k)));
            var mismatch = _s.And(Lt(j, rest.Length), _s.Not(Same(First(pos), rest.Side.Label(j))));
            var agree = _s.And(Eq(full.Yes, rest.Yes), Eq(full.No, rest.No));
            var both = _s.And(Active(full), Active(rest));
            relation = _s.And(relation, _s.Or(_s.Not(_s.And(both, valid)), _s.Or(agree, _s.Or(earlier, mismatch))));
        }
        Cond Active(ScheduleWord s) => _s.And(s.Path, s.Side.Present);
    }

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
        var yes = counts.Yes(length);
        var no = counts.No(length);
        var relation = CompareScheduleWords(new(side, length, yes, no, entry.Path));
        return st =>
        {
            var x = Count(st, a);
            var y = Count(st, b);
            Oblige(st, _s.Not(_s.And(_s.NonZero(x), _s.NonZero(y))),
                "inferred loop invariant fails on exit", method, pc);
            var same = _s.And(_s.Compare("=", side.Positive ? x : y, yes),
                _s.Compare("=", side.Positive ? y : x, no));
            st.Path = _s.And(st.Path, _s.And(same, relation));
        };
    }
}
