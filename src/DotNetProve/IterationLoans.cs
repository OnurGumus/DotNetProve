using System.Reflection.Metadata;

sealed partial class Proof
{
    // Backward branches delimit the repeated regions of a compiled method.
    // When several paths return to one header they belong to one loop.
    readonly record struct IterationWindow(int Header, int Last)
    {
        public static readonly IterationWindow Ended = new(0, -1);

        public static IterationWindow[] Find(List<Instruction> code, List<ExceptionRegion> handlers)
        {
            var loops = code.Where(i => i.Target >= 0 && i.Target <= i.Pc)
                .GroupBy(i => i.Target)
                .Select(g => new IterationWindow(g.Key, g.Max(i => i.Pc))).ToArray();
            // A continue inside a try block jumps back before the finally
            // block in the code, but that block still runs on every pass.
            for (int k = 0; k < loops.Length; k++)
                for (bool grew = true; grew;)
                {
                    grew = false;
                    foreach (var region in handlers)
                    {
                        int end = region.HandlerOffset + region.HandlerLength - 1;
                        if (region.TryOffset + region.TryLength <= loops[k].Header ||
                            region.TryOffset > loops[k].Last || end <= loops[k].Last) continue;
                        // A loop inside the try block does not contain its handler.
                        // It may start with the block. Only a jump back from the
                        // handler, as in a retry, then repeats the whole block.
                        if (region.TryOffset < loops[k].Header ||
                            region.TryOffset == loops[k].Header && loops[k].Last < region.HandlerOffset) continue;
                        loops[k] = loops[k] with { Last = end };
                        grew = true;
                    }
                }
            return loops;
        }

        public static IterationWindow? At(IterationWindow[] loops, int pc)
        {
            IterationWindow? scope = null;
            foreach (var loop in loops)
                if (loop.Header <= pc && pc <= loop.Last)
                    scope = Intersect(scope, loop);
            return scope;
        }

        public static IterationWindow? Intersect(IterationWindow? left, IterationWindow? right)
        {
            if (left is not { } a) return right;
            if (right is not { } b) return left;
            if (a == Ended || b == Ended) return Ended;
            return new(Math.Max(a.Header, b.Header), Math.Min(a.Last, b.Last));
        }
    }

    enum KnownSequence { Unknown, Local, LocalRow, Wrapper, Cursor, SharedPool }

    // The owner and two views of exactly the same range may have different
    // iteration lifetimes. Attach the restriction to each copy on the IL
    // stack, including copies stored in arguments and locals.
    // Reserved marks a reference to a number that may still be written.
    // Two values with the same Identity are copies of one such reference.
    // -1 means that it is not known which reference this is.
    readonly record struct ScopeValue(Lifetime Life, IterationWindow? Window = null, KnownSequence Sequence = KnownSequence.Unknown,
        TableFacts Table = TableFacts.Unknown, bool OwnsElements = false, OutsideObject Outside = default, bool Null = false,
        bool MaybeNull = false, bool True = false, bool Reserved = false, int Identity = -1, int Test = 0,
        int? SlotAddress = null, bool ScalarArray = false)
    {
        // Null, or zero, on every path so far. It adds nothing to what another
        // path stored except MaybeNull. True is a comparison that holds on
        // every path. Test says what a comparison tells about a variable:
        // slot + 1 if it means "not null", the negative if it means "null".
        public static readonly ScopeValue NullReference = new(Lifetime.Outer, Null: true);

        public static implicit operator ScopeValue(Lifetime value) => new(value);

        // Until a test rules it out, a possible null counts as unowned.
        public ScopeValue Strict => MaybeNull ? this with { Life = Life | Lifetime.Outer } : this;

        public ScopeValue At(int target) =>
            Window is { } loop && OwnershipRules.LeavesIteration(loop.Header, loop.Last, target)
                ? this with { Window = IterationWindow.Ended } : this;

        public ScopeValue Join(ScopeValue other) => SlotAddress != other.SlotAddress
            ? throw new Unsupported("ownership checks require a direct ref argument")
            : Null && other.Null ? this
            : Null ? other with { MaybeNull = true, True = false, Test = Test == other.Test ? Test : 0 }
            : other.Null ? this with { MaybeNull = true, True = false, Test = Test == other.Test ? Test : 0 } :
            new(Life | other.Life, IterationWindow.Intersect(Window, other.Window),
                Sequence == other.Sequence ? Sequence : KnownSequence.Unknown,
                (TableFacts)OwnershipRules.MeetTableFacts((int)Table, (int)other.Table, returning: false),
                OwnsElements && other.OwnsElements, Outside.Join(other.Outside),
                MaybeNull: MaybeNull || other.MaybeNull, True: True && other.True,
                Test: Test == other.Test ? Test : 0, Reserved: Reserved && other.Reserved, Identity: Identity == other.Identity ? Identity : -1,
                SlotAddress: SlotAddress, ScalarArray: ScalarArray && other.ScalarArray);
    }

    const string SpanEnumerator = "System.Span`1::GetEnumerator()System.Span`1/Enumerator<!0>";
    const string ReadOnlyEnumerator = "System.ReadOnlySpan`1::GetEnumerator()System.ReadOnlySpan`1/Enumerator<!0>";
    const string SpanMoveNext = "System.Span`1/Enumerator::MoveNext()Boolean";
    const string ReadOnlyMoveNext = "System.ReadOnlySpan`1/Enumerator::MoveNext()Boolean";
    const string SpanCurrent = "System.Span`1/Enumerator::get_Current()!0&";
    const string ReadOnlyCurrent = "System.ReadOnlySpan`1/Enumerator::get_Current()!0&";
}
