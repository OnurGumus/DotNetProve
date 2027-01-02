using System.Collections.Immutable;
using System.Numerics;

// The number a string was formatted from. Parsing that same string with the
// same invariant culture gives the number back.
sealed record FormattedNumber(Val Number, string Type, bool Invariant);

// The pieces appended to one DefaultInterpolatedStringHandler local so far.
sealed record InterpolatedText(ImmutableArray<Val> Parts, bool Invariant);

sealed partial class Proof
{
    const string InterpolationHandler = "System.Runtime.CompilerServices.DefaultInterpolatedStringHandler";
    // Current-culture text in C# assumes an ordinary negative sign: one to
    // CultureSign characters, none of them an ASCII digit or white space.
    // Every culture .NET ships has one. A NumberFormatInfo built by hand
    // need not. Separators and symbols are assumed to fit CultureReal.
    const ulong CultureSign = 16, CultureReal = 128;

    static readonly Val UnusedHandler = new("an unused interpolation handler", 0, null);

    static bool IntegerFormat(string type) => NumericFormat(type) &&
        type is not ("System.Single" or "System.Double" or "System.Decimal");

    // Decimal digits, least significant first. Each number has exactly one
    // such list, so asserting it restricts nothing else.
    readonly Dictionary<string, Val[]> _decimalDigits = new();

    Val[] DecimalDigits(Val magnitude)
    {
        if (_decimalDigits.TryGetValue(magnitude.Smt, out var known)) return known;
        int count = ConstantBits.Mask(magnitude.Width).ToString(System.Globalization.CultureInfo.InvariantCulture).Length;
        int width = (int)(BigInteger.Pow(10, count) - 1).GetBitLength();
        var digits = new Val[count];
        string sum = "";
        BigInteger power = 1;
        for (int i = 0; i < count; i++, power *= 10)
        {
            digits[i] = _s.Fresh($"digit{_regions.Count}_{i}", 4);
            _s.Defs.Append($"(assert (bvule {digits[i].Smt} #x9))\n");
            sum += $" (bvmul ((_ zero_extend {width - 4}) {digits[i].Smt}) (_ bv{power} {width}))";
        }
        _s.Defs.Append($"(assert (= ((_ zero_extend {width - magnitude.Width}) {magnitude.Smt}) (bvadd{sum})))\n");
        return _decimalDigits[magnitude.Smt] = digits;
    }

    // The current culture's negative sign. Code in one proof can't change the
    // culture, so every number uses the same one.
    (Val Length, string Bytes)? _negativeSign;
    bool _ordinarySign;

    (Val Length, string Bytes) NegativeSign(bool csharp)
    {
        if (_negativeSign is { } sign) return sign;
        Val length = _s.Fresh("negativeSignLen", 32);
        _s.Defs.Append($"(assert (bvule {length.Smt} (_ bv{(csharp ? CultureSign : StorageLimits.ConcatLimit(nativeWidth))} 32)))\n");
        string bytes = _s.FreshMem("negativeSign");
        if (csharp)
        {
            _ordinarySign = true;
            _s.Defs.Append($"(assert (bvuge {length.Smt} (_ bv1 32)))\n");
            string unit = $"(concat ({bytes} (bvor a (_ bv1 64))) ({bytes} (bvand a (bvnot (_ bv1 64)))))";
            string ordinary = $"(ite (bvule (bvsub {unit} #x0030) #x0009) #x002d {unit})";
            bytes = _s.MemFn($"(ite (= ((_ extract 0 0) a) #b0) ((_ extract 7 0) {ordinary}) ((_ extract 15 8) {ordinary}))");
        }
        return (_negativeSign = (length, bytes)).Value;
    }

    // UTF-16 bytes of an integer: its sign text, then its ASCII digits.
    string IntegerBytes(Val magnitude, Val length, Val signLength, bool invariant, bool csharp)
    {
        var digits = DecimalDigits(magnitude);
        string sign = invariant || signLength.K == 0 ? "(ite (= ((_ extract 0 0) a) #b0) #x2d #x00)" : $"({NegativeSign(csharp).Bytes} a)";
        Val last = _s.Name($"(bvsub ((_ zero_extend 32) {length.Smt}) (_ bv1 64))", 64);
        string digit = "#x0";
        for (int i = digits.Length - 1; i >= 0; i--)
            digit = $"(ite (= (bvsub {last.Smt} (bvlshr a (_ bv1 64))) (_ bv{i} 64)) {digits[i].Smt} {digit})";
        string text = $"(ite (= ((_ extract 0 0) a) #b0) (concat #x3 {digit}) #x00)";
        return _s.MemFn(signLength.K == 0 ? text
            : $"(ite (bvult (bvlshr a (_ bv1 64)) ((_ zero_extend 32) {signLength.Smt})) {sign} {text})");
    }

    Val CharacterText(Val c) => StringFromBytes("one character", OneIndex,
        _s.MemFn($"(ite (= a (_ bv0 64)) ((_ extract 7 0) {c.Smt}) ((_ extract 15 8) {c.Smt}))"));

    // C# passes a number to AppendFormatted or calls its ToString. F# has its
    // own lowering in FSharpInterpolation.
    bool FormatsText(Callee c, string[] types, State st, Frame f, int pc)
    {
        if (f.Method.M.IsFSharp || UsesZeroCore()) return false;
        if (c.Key.StartsWith(InterpolationHandler + "::", StringComparison.Ordinal)) return HandlerCall(c, types, st, f, pc);
        if (c.Key == "System.String::Create(System.IFormatProvider," + InterpolationHandler + "&)String")
        {
            RequireFrameworkMember(c);
            Val handler = st.Stack[^1], provider = st.Stack[^2];
            if (HandlerText(handler, st).Invariant != ReferenceEquals(provider, InvariantProvider))
                throw new Unsupported("String.Create with a different culture from its interpolated string");
            st.Stack.RemoveRange(st.Stack.Count - 2, 2);
            FinishHandler(handler, st, f, pc);
            return true;
        }
        int at = c.Key.IndexOf("::", StringComparison.Ordinal);
        if (at < 0 || !IntegerFormat(c.Key[..at])) return false;
        string type = c.Key[..at], name = Primitive(type);
        switch (c.Key[(at + 2)..])
        {
            case "ToString()String" or "ToString(System.IFormatProvider)String":
                RequireFrameworkMember(c);
                bool invariant = false;
                if (c.Sig.ParameterTypes.Length == 1) invariant = InvariantArgument(st, "ToString");
                if (st.Stack[^1].Ref is not { } address) return Unmodelled("ToString on an unknown number");
                st.Stack.RemoveAt(st.Stack.Count - 1);
                Val number = Load(st, address, SlotOf(type), f, pc);
                Allocates(st, "calls " + Short(c.Key), f, pc);
                st.Stack.Add(NumberText(number, type, st, f, pc, invariant));
                return true;
            case var member when member == $"Parse(String){name}" || member == $"Parse(String,System.IFormatProvider){name}":
                RequireFrameworkMember(c);
                bool exact = c.Sig.ParameterTypes.Length == 2 && InvariantArgument(st, "Parse");
                Val text = st.Stack[^1];
                if (text.Formatted is not { } source || source.Type != type)
                    return Unmodelled($"{Short(c.Key)} on text that was not formatted from the same type here");
                // An ordinary negative sign reads back as itself, but only
                // in the culture that wrote it.
                if (!exact) NegativeSign(csharp: true);
                if (exact != source.Invariant || !exact && !_ordinarySign)
                    return Unmodelled($"{Short(c.Key)} with a different culture from the one that formatted the number");
                st.Stack[^1] = source.Number;
                return true;
            default:
                return false;
        }

        static bool Unmodelled(string reason) => throw new Unsupported(reason);
    }

    bool InvariantArgument(State st, string member)
    {
        Val provider = st.Stack[^1];
        st.Stack.RemoveAt(st.Stack.Count - 1);
        // A null provider means the current culture.
        if (provider.IsNullLiteral) return false;
        return ReferenceEquals(provider, InvariantProvider) ? true
            : throw new Unsupported(member + " with a provider other than CultureInfo.InvariantCulture");
    }

    // Two integers of one type have the same text in the same culture only
    // when they are equal.
    Cond? SameNumberText(Val a, Val b) =>
        a.Formatted is { } x && b.Formatted is { } y && x.Type == y.Type && x.Invariant == y.Invariant && IntegerFormat(x.Type)
            && (x.Invariant || _ordinarySign) ? _s.Compare("=", x.Number, y.Number) : null;

    // The same template filled with the same values. The general comparison
    // would have to compare the texts position by position.
    static bool SamePieces(Val a, Val b)
    {
        if (a.Pieces is not { IsDefault: false } x || b.Pieces is not { IsDefault: false } y || x.Length != y.Length) return false;
        for (int i = 0; i < x.Length; i++)
        {
            if (ReferenceEquals(x[i], y[i])) continue;
            bool number = x[i].Formatted is { } m && y[i].Formatted is { } n && m.Type == n.Type && m.Invariant == n.Invariant
                && IntegerFormat(m.Type) && m.Number.Smt == n.Number.Smt;
            bool text = x[i].Span is { } s && y[i].Span is { } t && s.Mem == t.Mem && s.Start.Smt == t.Start.Smt
                && s.Length.Smt == t.Length.Smt && Smt.NullOf(x[i]).Smt == Smt.NullOf(y[i]).Smt;
            if (!number && !text) return false;
        }
        return true;
    }

    InterpolatedText HandlerText(Val address, State st) =>
        address.Held is { IsArg: false } local && st.Locals[local.Index].Handler is { } text ? text
            : throw new Unsupported("an interpolated string handler used outside its own expression");

    bool HandlerCall(Callee c, string[] types, State st, Frame f, int pc)
    {
        RequireFrameworkMember(c);
        var stack = st.Stack;
        int count = c.Sig.ParameterTypes.Length;
        if (stack.Count <= count || stack[^(count + 1)].Held is not { IsArg: false } local)
            throw new Unsupported("an interpolated string handler used outside its own expression");
        Val address = stack[^(count + 1)];
        void Append(Val part)
        {
            var text = HandlerText(address, st);
            st.Locals[local.Index] = UnusedHandler with { Handler = text with { Parts = text.Parts.Add(part) } };
        }
        switch (c.Key[(InterpolationHandler.Length + 2)..])
        {
            // The two integers only size the first buffer.
            case ".ctor(Int32,Int32)Void":
            case ".ctor(Int32,Int32,System.IFormatProvider)Void":
                bool invariant = count == 3 && InvariantArgument(st, "string interpolation");
                stack.RemoveRange(stack.Count - 3, 3);
                st.Locals[local.Index] = UnusedHandler with { Handler = new([], invariant) };
                return true;
            case "AppendLiteral(String)Void" or "AppendFormatted(String)Void":
                Append(stack[^1]);
                stack.RemoveRange(stack.Count - 2, 2);
                return true;
            case "AppendFormatted(!!0)Void`1":
                string type = types[0], full = "System." + Primitive(type);
                Val value = stack[^1];
                Append(full switch
                {
                    "System.String" => value,
                    "System.Boolean" => BooleanText(value),
                    "System.Char" => CharacterText(value),
                    _ when NumericFormat(full) => NumberText(value, full, st, f, pc, HandlerText(address, st).Invariant),
                    _ => throw new Unsupported("string interpolation of a value of type " + TypeShort(type))
                });
                stack.RemoveRange(stack.Count - 2, 2);
                return true;
            case "ToStringAndClear()String":
                stack.RemoveAt(stack.Count - 1);
                FinishHandler(address, st, f, pc);
                return true;
            default:
                throw new Unsupported("string interpolation with a format or alignment (" + Short(c.Key) + ")");
        }
    }

    void FinishHandler(Val address, State st, Frame f, int pc)
    {
        var parts = HandlerText(address, st).Parts;
        st.Locals[address.Held!.Index] = UnusedHandler;
        st.Stack.Add(Concat([.. parts], st, f, pc, interpolation: true) with { Pieces = parts });
    }
}
