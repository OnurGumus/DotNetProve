using System.Globalization;

sealed partial class Proof
{
    static string ShowFloat(ulong bits, int width) => width switch
    {
        16 => ((float)BitConverter.UInt16BitsToHalf((ushort)bits)).ToString("R", CultureInfo.InvariantCulture),
        32 => BitConverter.UInt32BitsToSingle((uint)bits).ToString("R", CultureInfo.InvariantCulture),
        64 => BitConverter.UInt64BitsToDouble(bits).ToString("R", CultureInfo.InvariantCulture),
        _ => throw new Unsupported("floating-point width " + width)
    };

    // Keep the actual bits in the stack and memory. Only IL floating-point
    // operations interpret them as IEEE values. In particular, binding a
    // contract result to the returned bits must work even for NaN and -0.
    static Val FloatBits(ulong bits, int width) => Smt.Const(bits, width) with { Number = NumberKind.Float };

    static string FormatOf(int width) => width switch
    {
        16 => "5 11", 32 => "8 24", 64 => "11 53",
        _ => throw new Unsupported("floating-point width " + width)
    };

    // Reuse an operation's FP term for the next operation. There is no
    // need to convert back from memory bits until the value is stored.
    readonly Dictionary<string, string> _floatingTerms = new();

    string FP(Val v)
    {
        _s.MixedTheory = true;
        return _floatingTerms.TryGetValue(v.Smt, out string fp) ? fp : $"((_ to_fp {FormatOf(v.Width)}) {v.Smt})";
    }

    // A choice belongs to one operation in one invocation of its lambda.
    // Sharing a sign across indices could prove a false Exists predicate.
    int _nan;
    Val NaNBits(int width)
    {
        string name = $"nan{_nan++}";
        if (_indices.Count == 0)
            return _s.Fresh(name, width);
        string sorts = string.Join(" ", _indices.Select(_ => "(_ BitVec 32)"));
        _s.Defs.Append($"(declare-fun {name} ({sorts}) (_ BitVec {width}))\n");
        return _s.Name($"({name} {string.Join(" ", _indices)})", width);
    }

    Val FloatResult(string expr, int width, bool canBeNaN = true)
    {
        string fp = _s.Term($"(_ FloatingPoint {FormatOf(width)})", expr);
        // SMT has just one NaN. to_ieee_bv on that value is unspecified,
        // even allowed to be a non-NaN. Allow any quiet NaN sign and payload
        // independently at every operation, including after a conversion.
        string bits = $"(fp.to_ieee_bv {fp})";
        if (canBeNaN)
        {
            ulong quiet = width switch { 16 => 0x7e00, 32 => 0x7fc00000, _ => 0x7ff8000000000000 };
            Val nan = _s.Binary("bvor", NaNBits(width), Smt.Const(quiet, width));
            bits = $"(ite (fp.isNaN {fp}) {nan} {bits})";
        }
        Val result = _s.Name(bits, width) with { Number = NumberKind.Float };
        _floatingTerms.Add(result.Smt, fp);
        return result;
    }

    Val ToFloat(Val v, int width, bool unsigned = false)
    {
        if (v.Number == NumberKind.Float && v.Width == width) return v;
        if (v.Number == NumberKind.Float)
            return FloatResult($"((_ to_fp {FormatOf(width)}) RNE {FP(v)})", width);
        // Conversion from an integer cannot yield NaN.
        string op = unsigned ? "to_fp_unsigned" : "to_fp";
        return FloatResult($"((_ {op} {FormatOf(width)}) RNE {v})", width, canBeNaN: false);
    }

    Val FloatToInteger(Val v, int bits, bool signed, int stackWidth, State st, Frame f, int pc, bool check)
    {
        // Small unchecked casts changed between .NET 10 and 11.
        if (!check && bits < 32)
            throw new Unsupported("unchecked floating-point conversion to a small integer");
        if (!check && (!world.Types.TryGetValue("System.Double", out var def) || def is not var (m, _)
            || m.R.GetAssemblyDefinition().Version.Major < 9))
            throw new Unsupported("unchecked floating-point conversion before .NET 9");
        if (v.Width == 16) v = ToFloat(v, 32);
        string format = FormatOf(v.Width);
        string x = _s.Term($"(_ FloatingPoint {format})", $"(fp.roundToIntegral RTZ {FP(v)})");
        ulong sign = 1UL << (bits - 1);
        string upper = $"((_ to_fp {format}) RNE {System.Numerics.BigInteger.One << (signed ? bits - 1 : bits)}.0)";
        string lower = signed ? $"(fp.neg {upper})" : $"(_ +zero {format})";
        Cond ok = _s.Name($"(and (fp.geq {x} {lower}) (fp.lt {x} {upper}))");
        Val result = _s.Name($"((_ fp.to_{(signed ? "s" : "u")}bv {bits}) RTZ {x})", bits);
        if (check)
            NumericGuard(st, ok, "overflows (checked conversion)", f, pc);
        else
        {
            // .NET 9+ saturates to the endpoint, with NaN mapped to zero.
            Val min = Smt.Const(signed ? sign : 0, bits), max = Smt.Const(signed ? sign - 1 : ConstantBits.Mask(bits), bits);
            result = _s.Ite(ok, result, _s.Ite(_s.Name($"(fp.isNaN {x})"), Smt.Const(0, bits),
                _s.Ite(_s.Name($"(fp.lt {x} {lower})"), min, max)));
        }
        return _s.Resize(result, stackWidth, signed);
    }

    Val FloatNegate(Val a) => _s.Binary("bvxor", a, Smt.Const(1UL << (a.Width - 1), a.Width)) with { Number = NumberKind.Float };

    Val FloatArithmetic(string op, Val a, Val b)
    {
        // System.Half performs arithmetic in Single, then rounds back.
        if (a.Width == 16)
            return ToFloat(FloatArithmetic(op, ToFloat(a, 32), ToFloat(b, 32)), 16);
        string x = FP(a), y = FP(b);
        if (op == "bvsrem")
        {
            // fp.rem rounds the quotient to nearest. IL truncates it. On
            // magnitudes a negative remainder means we must add |y| back.
            string rem = _s.Term($"(_ FloatingPoint {FormatOf(a.Width)})", $"(fp.rem (fp.abs {x}) (fp.abs {y}))");
            string mag = $"(ite (fp.isNegative {rem}) (fp.add RNE {rem} (fp.abs {y})) {rem})";
            return FloatResult($"(ite (fp.isNegative {x}) (fp.neg {mag}) {mag})", a.Width);
        }
        string kind = op switch
        {
            "bvadd" => "add", "bvsub" => "sub", "bvmul" => "mul", "bvsdiv" => "div",
            _ => throw new Unsupported("floating-point " + op)
        };
        return FloatResult($"(fp.{kind} RNE {x} {y})", a.Width);
    }

    Cond FloatCompare(string op, Val a, Val b)
    {
        // The .un instructions are also true for unordered operands.
        string kind = op switch
        {
            "=" => "eq", "bvslt" or "bvuge" => "lt", "bvsgt" or "bvule" => "gt",
            "bvsle" or "bvugt" => "leq", "bvsge" or "bvult" => "geq",
            _ => throw new Unsupported("floating-point comparison " + op)
        };
        Cond c = _s.Name($"(fp.{kind} {FP(a)} {FP(b)})");
        return op.StartsWith("bvu", StringComparison.Ordinal) ? _s.Not(c) : c;
    }

    // These predicates read the operand's bits. Their framework bodies
    // may use intrinsics for which WritesMemory has no IL to inspect.
    static bool FloatPredicate(Callee callee)
        => callee.Sig.ReturnType == "Boolean" && callee.Sig.ParameterTypes is ["Single" or "Double" or "System.Half"]
           && (callee.Key.StartsWith("System.Single::", StringComparison.Ordinal)
               || callee.Key.StartsWith("System.Double::", StringComparison.Ordinal)
               || callee.Key.StartsWith("System.Half::", StringComparison.Ordinal))
           && MethodName(callee.Key) is "IsNaN" or "IsInfinity" or "IsPositiveInfinity" or "IsNegativeInfinity"
               or "IsFinite" or "IsNormal" or "IsSubnormal" or "IsZero" or "IsNegative" or "IsPositive";

    Val FloatCall(Callee callee, string name, string type, Val a, Val b, State st, Frame f, int pc)
    {
        var unsupported = new Unsupported("a call to " + callee.Key);
        if (type == "System.Half")
        {
            if (a is null)
            {
                Half value = name switch
                {
                    "get_Zero" => Half.Zero, "get_One" => Half.One, "get_NegativeOne" => Half.NegativeOne,
                    "get_MaxValue" => Half.MaxValue, "get_MinValue" => Half.MinValue, "get_Epsilon" => Half.Epsilon,
                    "get_NaN" => Half.NaN, "get_NegativeZero" => Half.NegativeZero,
                    "get_PositiveInfinity" => Half.PositiveInfinity, "get_NegativeInfinity" => Half.NegativeInfinity,
                    _ => throw unsupported
                };
                return FloatBits(BitConverter.HalfToUInt16Bits(value), 16);
            }
            if (name is "op_Explicit" or "op_Implicit" or "op_CheckedExplicit")
            {
                Slot to = SlotOf(callee.Sig.ReturnType), from = SlotOf(callee.Sig.ParameterTypes[0]);
                if (from.Bits > 64 || to.Bits > 64) throw unsupported;
                if (to.Number == NumberKind.Float)
                    return ToFloat(a.Number == NumberKind.Float ? a : ToFloat(a, 32, !from.Signed), to.Bits);
                return FloatToInteger(a, to.Bits, to.Signed, to.StackWidth, st, f, pc, name == "op_CheckedExplicit");
            }
        }
        if (a?.Number != NumberKind.Float || b != null && (b.Number != NumberKind.Float || a.Width != b.Width))
            throw unsupported;
        string x = FP(a);
        Cond Test(string expr) => _s.Name(expr);
        Val Is(string expr) => _s.FromCond(Test(expr));
        if (b != null)
        {
            if (name is "Min" or "Max")
            {
                // Propagate NaNs and break a zero tie by its sign.
                string cmp = name == "Min" ? "lt" : "gt";
                string tieSign = name == "Min" ? "Negative" : "Positive";
                string y = FP(b);
                return _s.Ite(Test($"(or (fp.isNaN {x}) (fp.{cmp} {x} {y}) (and (fp.eq {x} {y}) (fp.is{tieSign} {x})))"), a, b);
            }
            Cond Eq() => FloatCompare("=", a, b);
            return name switch
            {
                "op_Addition" => FloatArithmetic("bvadd", a, b),
                "op_Subtraction" => FloatArithmetic("bvsub", a, b),
                "op_Multiply" => FloatArithmetic("bvmul", a, b),
                "op_Division" => FloatArithmetic("bvsdiv", a, b),
                "op_Modulus" => FloatArithmetic("bvsrem", a, b),
                "op_Equality" => _s.FromCond(Eq()),
                "op_Inequality" => _s.FromCond(_s.Not(Eq())),
                "op_LessThan" => _s.FromCond(FloatCompare("bvslt", a, b)),
                "op_GreaterThan" => _s.FromCond(FloatCompare("bvsgt", a, b)),
                "op_LessThanOrEqual" => _s.FromCond(FloatCompare("bvsle", a, b)),
                "op_GreaterThanOrEqual" => _s.FromCond(FloatCompare("bvsge", a, b)),
                "Equals" => Is($"(or (fp.eq {x} {FP(b)}) (and (fp.isNaN {x}) (fp.isNaN {FP(b)})))"),
                _ => throw unsupported
            };
        }
        ulong sign = 1UL << (a.Width - 1);
        return name switch
        {
            "IsNaN" => Is($"(fp.isNaN {x})"),
            "IsInfinity" => Is($"(fp.isInfinite {x})"),
            "IsPositiveInfinity" => Is($"(and (fp.isInfinite {x}) (fp.isPositive {x}))"),
            "IsNegativeInfinity" => Is($"(and (fp.isInfinite {x}) (fp.isNegative {x}))"),
            "IsFinite" => Is($"(not (or (fp.isNaN {x}) (fp.isInfinite {x})))"),
            "IsNormal" => Is($"(fp.isNormal {x})"),
            "IsSubnormal" => Is($"(fp.isSubnormal {x})"),
            "IsZero" => Is($"(fp.isZero {x})"),
            "IsNegative" => Is($"(bvslt {a.Smt} (_ bv0 {a.Width}))"),
            "IsPositive" => Is($"(bvsge {a.Smt} (_ bv0 {a.Width}))"),
            "Abs" => _s.Binary("bvand", a, Smt.Const(sign - 1, a.Width)) with { Number = NumberKind.Float },
            "Sqrt" when a.Width != 16 => FloatResult($"(fp.sqrt RNE {x})", a.Width),
            "op_Increment" => FloatArithmetic("bvadd", a, ToFloat(Smt.Const(1, 32), a.Width)),
            "op_Decrement" => FloatArithmetic("bvsub", a, ToFloat(Smt.Const(1, 32), a.Width)),
            "op_UnaryNegation" => FloatNegate(a),
            "op_UnaryPlus" => a,
            _ => throw unsupported
        };
    }
}
