using System.Collections.Immutable;

sealed partial class Proof
{
    const string TuplePrefix = "System.Tuple`";

    // F# (a, b) up to seven items. A larger one nests the rest in an eighth.
    static bool ReferenceTuple(string type) => TupleArity(OpenName(type)) != 0 && type.EndsWith('>');

    static int TupleArity(string open) =>
        open.Length == TuplePrefix.Length + 1 && open.StartsWith(TuplePrefix, StringComparison.Ordinal)
        && open[^1] is >= '2' and <= '7' ? open[^1] - '0' : 0;

    static bool TupleConstructor(Callee ctor) =>
        ctor.Key.IndexOf("::.ctor(", StringComparison.Ordinal) is > 0 and var end
        && TupleArity(ctor.Key[..end]) is not 0 and var count && ctor.Sig.ParameterTypes.Length == count;

    // The zero-based item that a getter reads, or -1.
    static int TupleItem(Callee callee)
    {
        int end = callee.Key.IndexOf("::get_Item", StringComparison.Ordinal);
        if (end < 0 || !callee.HasThis || TupleArity(callee.Key[..end]) is not (not 0 and var count)) return -1;
        for (int i = 0; i < count; i++)
            if (callee.Key[end..] == $"::get_Item{i + 1}()!{i}") return i;
        return -1;
    }

    // Item1 is on top.
    static ImmutableStack<Val> TupleItems(IEnumerable<Val> items) =>
        items.Reverse().Aggregate(ImmutableStack<Val>.Empty, (stack, item) => stack.Push(item));

    // F# compares tuples item by item, and the first difference decides.
    // Relational operators use IEEE comparison for a floating-point
    // item. NaN is unordered, so it cannot tie and pass to the next item.
    Cond CompareTuples(string op, Val a, Val b, string[] types, Cond path)
    {
        if (a is not { Smt: "pair", Items: { } left } || b is not { Smt: "pair", Items: { } right }
            || left.Count() != types.Length || right.Count() != types.Length
            || Smt.NullOf(a).K != false || Smt.NullOf(b).K != false)
            throw new Unsupported("comparing an unknown F# tuple");
        var items = left.Zip(right, types).Select(item =>
        {
            var (x, y, type) = item;
            CheckElementName(type);
            if (type is "Single" or "Double")
            {
                int width = type == "Single" ? 32 : 64;
                if (x.Number != NumberKind.Float || y.Number != NumberKind.Float || x.Width != width || y.Width != width)
                    throw new Unsupported("comparing a tuple item of type " + type);
                if (width == 64 && ExactRatioKeys(x, y, path) is { } keys)
                    return (X: keys.Left, Y: keys.Right, Signed: true);
                return (X: x, Y: y, Signed: true);
            }
            Slot slot = FunctionalScalar(type, "tuple comparison");
            if (FrameworkTime(slot.Type) || FrameworkRune(slot.Type) || x.Number != NumberKind.Bits || y.Number != NumberKind.Bits
                || x.Width <= 0 || x.Width != y.Width)
                throw new Unsupported("comparing a tuple item of type " + type);
            return (X: x, Y: y, slot.Signed);
        }).ToArray();
        Cond Compare(string relation, (Val X, Val Y, bool Signed) item) =>
            item.X.Number == NumberKind.Float
                ? FloatCompare(relation, item.X, item.Y)
                : _s.Compare(item.Signed ? relation : relation.Replace("bvs", "bvu"), item.X, item.Y);

        if (op == "=")
            return items.Aggregate(Cond.True, (all, item) => _s.And(all, Compare("=", item)));
        string strict = op is "bvslt" or "bvsle" ? "bvslt" : "bvsgt";
        Cond result = Compare(op, items[^1]);
        for (int i = items.Length - 2; i >= 0; i--)
            result = _s.Or(Compare(strict, items[i]), _s.And(Compare("=", items[i]), result));
        return result;
    }
}
