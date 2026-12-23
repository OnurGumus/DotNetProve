sealed partial class Proof
{
    // Backward branches delimit the repeated regions of a compiled method.
    // When several paths return to one header they belong to one loop.
    readonly record struct IterationWindow(int Header, int Last)
    {
        public static readonly IterationWindow Ended = new(0, -1);

        public static IterationWindow[] Find(List<Instruction> code) =>
            code.Where(i => i.Target >= 0 && i.Target <= i.Pc)
                .GroupBy(i => i.Target)
                .Select(g => new IterationWindow(g.Key, g.Max(i => i.Pc))).ToArray();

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

    enum KnownSequence { Unknown, Local, LocalRow, Wrapper, Cursor }

    // The owner and two views of exactly the same range may have different
    // iteration lifetimes. Attach the restriction to each copy on the IL
    // stack, including copies stored in arguments and locals.
    // Reserved marks a reference to a number that may still be written.
    // Two values with the same Identity are copies of one such reference.
    // -1 means that it is not known which reference this is.
    readonly record struct ScopeValue(Lifetime Life, IterationWindow? Window = null, KnownSequence Sequence = KnownSequence.Unknown,
        TableFacts Table = TableFacts.Unknown, bool OwnsElements = false, bool Reserved = false, int Identity = -1)
    {
        public static implicit operator ScopeValue(Lifetime value) => new(value);

        public ScopeValue At(int target) =>
            Window is { } loop && OwnershipRules.LeavesIteration(loop.Header, loop.Last, target)
                ? this with { Window = IterationWindow.Ended } : this;

        public ScopeValue Join(ScopeValue other) =>
            new(Life | other.Life, IterationWindow.Intersect(Window, other.Window),
                Sequence == other.Sequence ? Sequence : KnownSequence.Unknown,
                (TableFacts)OwnershipRules.MeetTableFacts((int)Table, (int)other.Table, returning: false),
                OwnsElements && other.OwnsElements, Reserved && other.Reserved,
                Identity == other.Identity ? Identity : -1);
    }

    const string SpanEnumerator = "System.Span`1::GetEnumerator()System.Span`1/Enumerator<!0>";
    const string ReadOnlyEnumerator = "System.ReadOnlySpan`1::GetEnumerator()System.ReadOnlySpan`1/Enumerator<!0>";
    const string SpanMoveNext = "System.Span`1/Enumerator::MoveNext()Boolean";
    const string ReadOnlyMoveNext = "System.ReadOnlySpan`1/Enumerator::MoveNext()Boolean";
    const string SpanCurrent = "System.Span`1/Enumerator::get_Current()!0&";
    const string ReadOnlyCurrent = "System.ReadOnlySpan`1/Enumerator::get_Current()!0&";
}
