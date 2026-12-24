using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// Only the compiler's temporary capture array. Argument expressions still
// run as ordinary IL, including calls, branches and arithmetic checks.
sealed record Interpolation(int Region, string[] Literals, ImmutableArray<(string Type, Val Value)> Holes);

sealed partial class Proof
{
    bool StartInterpolation(Module m, EntityHandle element, State st, MethodRef method, int pc)
    {
        var stack = st.Stack;
        if (!m.IsFSharp || stack.Count < 2 || stack[^1].K is not ulong count || UsesZeroCore() ||
            !FrameworkType(m, element, "System.Object") || Smt.NullOf(stack[^2]).K != false ||
            LiteralText(stack[^2]) is not string format || !format.Contains("%P(", StringComparison.Ordinal))
            return false;

        // Only plain holes. Widths, explicit formats and printf conversions
        // can change both the text and whether formatting throws.
        var literals = new List<string>();
        int start = 0;
        for (int i = 0; i < format.Length; i++)
        {
            if (format[i] != '%') continue;
            if (format.AsSpan(i).StartsWith("%%")) { i++; continue; }
            if (!format.AsSpan(i).StartsWith("%P()"))
                throw new Unsupported("a format specifier in an F# interpolated string");
            literals.Add(format[start..i].Replace("%%", "%"));
            i += 3;
            start = i + 1;
        }
        if (count == 0 || count != (ulong)literals.Count) return false;
        literals.Add(format[start..].Replace("%%", "%"));
        // The object[] stays live while the holes run. Only its storage
        // needs a region, since the initializer cannot expose the array.
        int region = _regions.Count;
        int stride = StorageLayout.ReferenceBytes(nativeWidth);
        Val length = Smt.Const(count, 32);
        CheckPayload(st, length, stride, method, pc);
        StartArray(st, region, length, stride);
        _regions.Add(new("F# interpolation capture", ScaledBytes(length, stride), Logical: true));
        stack[^1] = new Val("interpolation", 0, null) { Format = new(region, literals.ToArray(), []) };
        return true;
    }

    // Around each conditional branch fsc spills the index, both copies of
    // the array and any format, then immediately restores the stack. Only
    // elide an exact round trip through otherwise unobserved temporaries.
    bool CaptureSpill(Frame f, int pc, List<Val> stack, ref BlobReader next)
    {
        var code = Instructions(f, annotated: false, forwardSwitches: true);
        if (code == null) return false;
        int start = code.FindIndex(x => x.Pc == pc);
        if (start < 0) return false;
        var temps = new HashSet<int>();
        int end = start;
        while (end < code.Count && code[end].StoresLocal)
        {
            int local = code[end++].Local;
            if (!temps.Add(local) || f.LocalRegion[local] >= 0) return false;
        }
        int count = stack[^2].Format == null ? 3 : 4;
        if (temps.Count != count || count > stack.Count || end + count > code.Count ||
            stack[^1].Width != 32 || f.LocalSlots[code[start].Local] is not { Kind: 's', Bits: 32, Number: NumberKind.Bits })
            return false;
        for (int i = end - 1; i >= start; i--, end++)
            if (!code[end].LoadsLocal || code[end].Local != code[i].Local) return false;
        int after = code[end - 1].End;
        if (code.Any(x => (x.Pc < pc || x.Pc >= after) && temps.Contains(x.Local)) ||
            BranchTargets(f.Il).Any(target => target > pc && target < after)) return false;
        next.Offset = after;
        return true;
    }

    bool CaptureHole(Module m, EntityHandle boxed, State st, MethodRef method, int pc, ref BlobReader next)
    {
        var stack = st.Stack;
        if (stack.Count < 5 || stack[^3].Format is not { } format) return false;
        var il = next;
        string type = m.TypeName(boxed);
        if (!ReferenceEquals(stack[^3], stack[^4]) || stack[^2].K != (ulong)format.Holes.Length ||
            il.RemainingBytes < 5 || il.ReadByte() != (byte)ILOpCode.Stelem ||
            !FrameworkType(m, MetadataTokens.EntityHandle(il.ReadInt32()), "System.Object") ||
            !FrameworkType(m, boxed, type))
            throw new Unsupported("an unrecognized F# interpolation capture");

        UseArray(st, format.Region, method, pc);
        Val value = stack[^1];
        // Formatting starts only after every argument has been evaluated.
        if (type is not ("System.String" or "System.Boolean") && !NumericFormat(type))
            throw new Unsupported("an F# interpolated string containing " + type);
        stack.RemoveRange(stack.Count - 3, 3);
        stack[^1] = stack[^1] with { Format = format with { Holes = format.Holes.Add((type, value)) } };
        next = il;
        return true;
    }

    bool FinishInterpolation(Module m, Callee ctor, State st, Frame f, int pc, ref BlobReader next)
    {
        var stack = st.Stack;
        if (stack.Count < 3 || stack[^2].Format is not { } format) return false;
        var il = next;
        if (!ctor.HasThis || !stack[^1].IsNullLiteral || format.Holes.Length + 1 != format.Literals.Length ||
            !FSharpMember(ctor) || ctor.Key != "Microsoft.FSharp.Core.PrintfFormat`5::.ctor(String,Object[],System.Type[])Void" ||
            ctor.TypeArgs is not ["String", FSharpUnit, "String", "String", _] ||
            il.RemainingBytes < 5 || il.ReadByte() != (byte)ILOpCode.Call)
            throw new Unsupported("an unrecognized F# interpolation constructor");
        var print = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
        // Debug keeps the sprintf wrapper. Release inlines its call.
        const string signature = "(Microsoft.FSharp.Core.PrintfFormat`4<!!0," + FSharpUnit + ",String,String>)!!0`1";
        if (print.HasThis || !FSharpMember(print) || print.MethodArgs is not ["String"] ||
            print.Key is not ("Microsoft.FSharp.Core.PrintfModule::PrintFormatToStringThen" + signature or
                "Microsoft.FSharp.Core.ExtraTopLevelOperators::PrintFormatToString" + signature))
            throw new Unsupported("an unrecognized F# interpolation printer");

        UseArray(st, format.Region, f.Method, pc);
        var parts = new Val[2 * format.Holes.Length + 1];
        for (int i = 0; i < format.Holes.Length; i++)
        {
            parts[2 * i] = LiteralString(format.Literals[i]);
            var (type, value) = format.Holes[i];
            parts[2 * i + 1] = type switch
            {
                "System.String" => value,
                "System.Boolean" => BooleanText(value),
                _ => NumberText(value, type, st, f, pc, invariant: false)
            };
        }
        parts[^1] = LiteralString(format.Literals[^1]);
        stack.RemoveRange(stack.Count - 3, 3);
        stack.Add(Concat(parts, st, f, pc, interpolation: true));
        next = il;
        return true;
    }

    static bool NumericFormat(string type) => type is "System.SByte" or "System.Byte" or "System.Int16" or
        "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
        or "System.Single" or "System.Double" or "System.Decimal";

    // Newer F# compilers can lower a hole straight to constrained
    // Object.ToString. Only dispatch on a known framework primitive.
    bool FSharpToString(Module m, State st, Frame f, int pc, ref BlobReader next)
    {
        var il = next;
        if (!m.IsFSharp || UsesZeroCore() || il.RemainingBytes < 9 || st.Stack.Count == 0 ||
            st.Stack[^1].Ref is not { } address)
            return false;
        var token = MetadataTokens.EntityHandle(il.ReadInt32());
        string type = m.TypeName(token);
        if ((type != "System.Boolean" && !NumericFormat(type)) || !FrameworkType(m, token, type)
            || il.ReadByte() != (byte)ILOpCode.Callvirt) return false;
        var call = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
        if (!call.HasThis || call.Key != "System.Object::ToString()String") return false;
        RequireFrameworkMember(call);
        Val value = Load(st, address, SlotOf(type), f, pc);
        if (type != "System.Boolean") Allocates(st, "calls " + type + "::ToString", f, pc);
        st.Stack[^1] = type == "System.Boolean" ? BooleanText(value) : NumberText(value, type, st, f, pc, invariant: false);
        next = il;
        return true;
    }

    // F# 'string n' calls the primitive's ToString(null, InvariantCulture).
    // Consume the provider only when it feeds exactly this overload.
    bool InvariantNumber(Module m, Callee getter, State st, Frame f, int pc, ref BlobReader next)
    {
        var il = next;
        var stack = st.Stack;
        if (!m.IsFSharp || getter.HasThis || getter.Key != "System.Globalization.CultureInfo::get_InvariantCulture()System.Globalization.CultureInfo" ||
            UsesZeroCore() || stack.Count < 2 || !stack[^1].IsNullLiteral || stack[^2].Ref is not { } address ||
            il.RemainingBytes < 5 || il.ReadByte() != (byte)ILOpCode.Call) return false;
        var call = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
        string type = call.Key[..call.Key.IndexOf("::", StringComparison.Ordinal)];
        if (!call.HasThis || !NumericFormat(type) || call.Key != type + "::ToString(String,System.IFormatProvider)String")
            return false;
        RequireFrameworkMember(getter);
        RequireFrameworkMember(call);
        Allocates(st, "calls " + Short(call.Key), f, pc);
        Val number = Load(st, address, SlotOf(type), f, pc);
        stack.RemoveRange(stack.Count - 2, 2);
        stack.Add(NumberText(number, type, st, f, pc, invariant: true));
        next = il;
        return true;
    }

    Val BooleanText(Val value)
    {
        Cond yes = _s.NonZero(value);
        var t = LiteralString("True");
        var f = LiteralString("False");
        string bytes = _s.MemFn($"(ite {yes.Smt} ({_constantMem[t.Span!.Mem]} a) ({_constantMem[f.Span!.Mem]} a))");
        // Boolean.ToString returns one of the two cached strings.
        Val id = _s.Ite(yes, StringIdOf(t)!, StringIdOf(f)!);
        return FormattedText(_s.Ite(yes, t.Span.Length, f.Span.Length), bytes, id);
    }

    Val NumberText(Val number, string type, State st, Frame f, int pc, bool invariant)
    {
        RequireExactWitness("numeric formatting");
        if (_indices.Count != 0) throw new Unsupported("numeric formatting in a quantified predicate");
        Val CheckedText(Val length)
        {
            // A culture component can itself be a maximum-length string.
            // Check the completed number before restricting the success path.
            if (!invariant)
                StringThrows(st, _s.Compare("bvule", length, Smt.Const(StorageLimits.ConcatLimit(nativeWidth), 32)),
                    "formats a number longer than .NET allows", f, pc);
            return FormattedText(length, _s.FreshMem($"formattedBytes{_regions.Count}"));
        }
        Slot slot = SlotOf(type);
        if (slot.Number is NumberKind.Float or NumberKind.Decimal)
        {
            // Invariant general format fits even a signed decimal with 29
            // digits or a round-trip double with an exponent. Cultures may
            // supply arbitrary separators and even empty NaN symbols.
            Val size = _s.Fresh($"formattedLen{_regions.Count}", 32);
            if (invariant || slot.Number == NumberKind.Decimal)
                _s.Defs.Append($"(assert (bvuge {size.Smt} (_ bv1 32)))\n");
            if (invariant)
                _s.Defs.Append($"(assert (bvule {size.Smt} (_ bv32 32)))\n");
            return CheckedText(size);
        }
        Val bits = _s.Resize(number, slot.Bits, false);
        Val zero = Smt.Const(0, slot.Bits);
        Cond negative = slot.Signed ? _s.Compare("bvslt", bits, zero) : Cond.False;
        // Unsigned magnitude also works for MinValue.
        Val magnitude = _s.Ite(negative, _s.Binary("bvsub", zero, bits), bits);
        Val digits = OneIndex;
        for (ulong power = 10; power <= ConstantBits.Mask(slot.Bits); power *= 10)
        {
            digits = _s.Ite(_s.Compare("bvuge", magnitude, Smt.Const(power, slot.Bits)),
                _s.Binary("bvadd", digits, OneIndex), digits);
            if (power > ulong.MaxValue / 10) break;
        }
        // Direct interpolation uses the current culture. Its negative
        // sign is a configurable string, including the empty string.
        Val length = digits;
        if (negative.K != false)
        {
            Val sign = OneIndex;
            if (!invariant)
            {
                sign = _s.Fresh($"negativeSignLen{_regions.Count}", 32);
                _s.Defs.Append($"(assert (bvule {sign.Smt} (_ bv{StorageLimits.ConcatLimit(nativeWidth)} 32)))\n");
            }
            length = _s.Ite(negative, _s.Binary("bvadd", digits, sign), digits);
        }
        return CheckedText(length);
    }

    Val FormattedText(Val length, string bytes, Val? id = null)
    {
        int region = _regions.Count;
        _regions.Add(new("formatted value", _s.Binary("bvmul", _s.Resize(length, 64, false), Smt.Const(2, 64))));
        _constantMem[region] = bytes;
        _stringMem.Add(region);
        return new("string", 0, null, Span: new(region, Smt.Const(0, 64), length, 2, id));
    }
}
