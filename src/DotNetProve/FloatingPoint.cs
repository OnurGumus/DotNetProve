using System.Globalization;
using System.Reflection.Metadata;

sealed partial class World
{
    internal const string SingleBitsKey = "System.BitConverter::SingleToInt32Bits(Single)Int32";

    // A signature lookup alone can bind an unread dependency to CoreLib.
    // Resolve the owner before either execution or predicate write analysis.
    Module? ResolveSingleBitsOwner(Module caller, AssemblyReferenceHandle handle)
    {
        if (handle.IsNil) return null;
        var reference = caller.R.GetAssemblyReference(handle);
        var requested = reference.GetAssemblyName();
        if (reference.Culture.IsNil && FrameworkReference(requested.Name!, Convert.ToHexString(requested.GetPublicKeyToken() ?? [])))
            return Types.GetValueOrDefault("System.Object")?.M;

        Module? owner = null;
        foreach (var m in Modules)
        {
            if (!m.R.IsAssembly || !SatisfiesReference(requested, m.ShimTarget ?? m.R.GetAssemblyDefinition().GetAssemblyName()))
                continue;
            if (owner != null) return null;
            owner = m;
        }
        return owner;
    }
}

sealed partial class Smt
{
    public static string FormatOf(int width)
    {
        string format = FloatRules.Format(width);
        return format.Length != 0 ? format : throw new Unsupported("floating-point width " + width);
    }

    public SingleBounds? Singles;
    readonly Dictionary<string, string> _floatingTerms = new();

    public string FP(Val v)
    {
        MixedTheory = true;
        return _floatingTerms.TryGetValue(v.Smt, out string? fp) ? fp : $"((_ to_fp {FormatOf(v.Width)}) {v.Smt})";
    }

    public void RecordFloat(Val bits, string fp) => _floatingTerms[bits.Smt] = fp;

    // A returned struct travels through memory, a packed value and
    // often a second local. Carry the IEEE terms of intact fields across
    // those copies. A partial overwrite or an unknown address loses the
    // corresponding shortcut. Bit-level reads still use the actual bytes.
    readonly record struct FloatField(ulong Offset, int Bytes, string Term);
    readonly Dictionary<string, List<FloatField>> _floatFields = [];

    public void StoreFloats(string previous, string next, ulong start, int bytes, Val bits)
    {
        if (start == 0 && bytes >= 4) Singles?.NoteSource(next, bits.Smt, 0);
        if (!_floatChoice || SharesDefinitions || start > ulong.MaxValue - (ulong)bytes) return;
        List<FloatField>? fields = null;
        if (_floatFields.TryGetValue(previous, out var prior))
            foreach (var field in prior)
                if (field.Offset >= start + (ulong)bytes || field.Offset + (ulong)field.Bytes <= start)
                    (fields ??= []).Add(field);
        if (bits.Width == bytes * 8 && _floatingTerms.TryGetValue(bits.Smt, out var term))
            (fields ??= []).Add(new(start, bytes, term));
        if (_floatFields.TryGetValue(bits.Smt, out var packed))
            foreach (var field in packed)
                if (field.Offset + (ulong)field.Bytes <= (ulong)bytes)
                    (fields ??= []).Add(field with { Offset = start + field.Offset });
        if (fields != null) _floatFields[next] = fields;
    }

    public void LoadFloats(string memory, ulong start, int bytes, Val read)
    {
        if (bytes >= 4) Singles?.NoteSource(read.Smt, memory, start);
        if (SharesDefinitions || !_floatFields.TryGetValue(memory, out var fields)) return;
        List<FloatField>? packed = null;
        foreach (var field in fields)
        {
            if (field.Offset < start || field.Offset + (ulong)field.Bytes - start > (ulong)bytes) continue;
            if (field.Bytes == bytes) RecordFloat(read, field.Term);
            else (packed ??= []).Add(field with { Offset = field.Offset - start });
        }
        if (packed != null) _floatFields[read.Smt] = packed;
    }

    // Keep the original arithmetic visible to the solver after a join.
    // Reinterpreting the joined bits would hide it behind NaN payload
    // selection and fp.to_ieee_bv. Bit-level consumers still use the bits.
    void JoinFloat(Val result, Cond c, Val a, Val b)
    {
        _floatChoice = true;
        RecordFloat(result, Term($"(_ FloatingPoint {FormatOf(a.Width)})", $"(ite {c.Smt} {FP(a)} {FP(b)})"));
        Singles?.Track(result, "join", a, b);
    }
}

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

    string FP(Val v) => _s.FP(v);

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
        string fp = _s.Term($"(_ FloatingPoint {Smt.FormatOf(width)})", expr);
        // SMT has just one NaN. to_ieee_bv on that value is unspecified,
        // even allowed to be a non-NaN. Allow any quiet NaN sign and payload
        // independently at every operation, including after a conversion.
        string bits = $"(fp.to_ieee_bv {fp})";
        if (canBeNaN)
        {
            ulong quiet = NumericModel.QuietNaNMask(width);
            Val nan = _s.Binary("bvor", NaNBits(width), Smt.Const(quiet, width));
            bits = $"(ite (fp.isNaN {fp}) {nan} {bits})";
        }
        Val result = _s.Name(bits, width) with { Number = NumberKind.Float };
        _s.RecordFloat(result, fp);
        return result;
    }

    // The int a double was converted from, which it holds exactly.
    readonly Dictionary<string, Val> _convertedInts = new();
    readonly Dictionary<string, (Val Numerator, Val Denominator)> _integerRatios = new();

    Val ToFloat(Val v, int width, bool unsigned = false)
    {
        if (v.Number == NumberKind.Float && v.Width == width) return v;
        bool floating = v.Number == NumberKind.Float;
        string op = FloatRules.ConversionOpcode(floating, unsigned);
        Val result = FloatResult($"((_ {op} {Smt.FormatOf(width)}) RNE {(floating ? FP(v) : v.Smt)})", width, canBeNaN: floating);
        if (!floating && !unsigned && width == 32 && v.Width == 32)
            _s.Singles?.ConvertMask(v, result);
        if (!floating && !unsigned && v.Width is 32 or 64 && width == 64 && _indices.Count == 0)
            _ratioIntegers[result.Smt] = v;
        if (!floating && !unsigned && v.Width == 32 && width == 64) _convertedInts[result.Smt] = v;
        return result;
    }

    bool SaturatingCasts => world.FrameworkCoreVersion?.Major >= 9;

    Val FloatToInteger(Val v, int bits, bool signed, int stackWidth, State st, Frame f, int pc, bool check)
    {
        // Small unchecked casts changed between .NET 10 and 11.
        if (NumericCalls.ConversionWidth(bits, check) == 0)
            throw new Unsupported("unchecked floating-point conversion to a small integer");
        if (v.Width == 16) v = ToFloat(v, NumericCalls.Promote(v.Width));
        string format = Smt.FormatOf(v.Width);
        string x = _s.Term($"(_ FloatingPoint {format})", $"(fp.roundToIntegral RTZ {FP(v)})");
        ulong maximum = NumericCalls.FloatLimit(bits, signed, lower: false);
        string upper = $"((_ to_fp {format}) RNE {System.Numerics.BigInteger.One + maximum}.0)";
        string lower = signed ? $"(fp.neg {upper})" : $"(_ +zero {format})";
        Cond ok = _s.Name($"(and (fp.geq {x} {lower}) (fp.lt {x} {upper}))");
        Val result = _s.Name($"((_ fp.to_{(signed ? "s" : "u")}bv {bits}) RTZ {x})", bits);
        if (check)
            NumericGuard(st, ok, "overflows (checked conversion)", f, pc, "System.OverflowException");
        else if (!SaturatingCasts)
        {
            // The target only matters outside the range after truncation.
            // NaN and infinities also fail ok. Never assume the guard.
            if (bits != 32 || !signed || !TryBoundCast(v, result, st.Path))
                CheckCastRange(_s.And(st.Path, _s.Not(ok)));
        }
        else
        {
            // .NET 9+ saturates to the endpoint, with NaN mapped to zero.
            Val min = Smt.Const(NumericCalls.FloatLimit(bits, signed, lower: true), bits), max = Smt.Const(maximum, bits);
            result = _s.Ite(ok, result, _s.Ite(_s.Name($"(fp.isNaN {x})"), Smt.Const(0, bits),
                _s.Ite(_s.Name($"(fp.lt {x} {lower})"), min, max)));
        }
        return _s.Resize(result, stackWidth, signed);
    }

    // A predicate runs on its index range alone. Wait until its caller
    // knows which indices it visits before asking about a possible bad cast.
    List<Cond>? _predicateCasts;

    void CheckScanCasts(List<Cond> casts, Cond entry, string q, Val lo, string earlier, string prior)
    {
        // Reaching any later index requires the first callback to continue.
        // This necessary condition is exact for the first two positions.
        string first = $"(let ((p_{q} {lo.Smt})) {earlier})";
        Cond visits = _s.Name($"(or (= {q} {lo.Smt}) {first})");
        Cond initial = _s.Name($"(bvule (bvsub {q} {lo.Smt}) #x00000001)");
        foreach (var outside in casts)
        {
            Cond possible = _s.And(entry, _s.And(visits, outside));
            if (Answer(possible, 500) == "unsat") continue;
            CheckCastRange(_s.And(possible, initial));
            // Building a model for a quantified floating-point array can
            // exhaust the solver's memory. A timeout here still skips.
            CheckCastRange(_s.And(possible, _s.Name(prior)), 500);
        }
    }

    void CheckCastRange(Cond outside, int limitMs = 60000)
    {
        if (_predicateCasts != null)
        {
            _predicateCasts.Add(outside);
            return;
        }
        // A preceding ForAll may supply the bounds on an array element.
        string answer = _s.Quantifiers.Count == 0 ? Answer(outside, limitMs)
            : Answer(outside, limitMs, hints: _s.QuantifierHints());
        if (answer != "unsat" && _s.Quantifiers.Count != 0)
            answer = Answer(outside, limitMs, defs: QuantifiedDefinitions(_s.Defs.ToString()));
        if (answer != "unsat")
            throw new Unsupported(answer == "sat"
                ? "unchecked floating-point conversion outside the integer range is target-dependent"
                : "could not establish the range of an unchecked floating-point conversion");
    }

    Val FloatNegate(Val a) => _s.Binary("bvxor", a, Smt.Const(NumericCalls.FloatMask(a.Width, sign: true), a.Width)) with { Number = NumberKind.Float };

    Val FloatArithmetic(string op, Val a, Val b)
    {
        // System.Half performs arithmetic in Single, then rounds back.
        int width = NumericCalls.Promote(a.Width);
        if (width == 0) throw new Unsupported("floating-point width " + a.Width);
        if (width != a.Width)
            return ToFloat(FloatArithmetic(op, ToFloat(a, width), ToFloat(b, width)), a.Width);
        string x = FP(a), y = FP(b);
        if (op == "bvsrem")
        {
            // fp.rem rounds the quotient to nearest. IL truncates it. On
            // magnitudes a negative remainder means we must add |y| back.
            string rem = _s.Term($"(_ FloatingPoint {Smt.FormatOf(a.Width)})", $"(fp.rem (fp.abs {x}) (fp.abs {y}))");
            string mag = $"(ite (fp.isNegative {rem}) (fp.add RNE {rem} (fp.abs {y})) {rem})";
            return FloatResult($"(ite (fp.isNegative {x}) (fp.neg {mag}) {mag})", a.Width);
        }
        string kind = NumericModel.FloatOperation(op);
        if (kind.Length == 0) throw new Unsupported("floating-point " + op);
        Val result = FloatResult($"(fp.{kind} RNE {x} {y})", a.Width);
        _s.Singles?.Track(result, kind, a, b);
        RatioOperation(kind, a, b, result);
        if (kind == "div" && _convertedInts.TryGetValue(a.Smt, out var numerator)
            && _convertedInts.TryGetValue(b.Smt, out var denominator))
            _integerRatios[result.Smt] = (numerator, denominator);
        return result;
    }

    Cond FloatCompare(string op, Val a, Val b)
    {
        // The .un instructions are also true for unordered operands.
        string kind = NumericModel.FloatRelation(op);
        if (kind.Length == 0) throw new Unsupported("floating-point comparison " + op);
        string expression = $"(fp.{kind} {FP(a)} {FP(b)})";
        Cond c = _s.Name(expression);
        if (_s.Singles is { } singles && a.Width == 32)
        {
            if (a.K is ulong left) singles.SuggestEndpoint(b, BitConverter.UInt32BitsToSingle((uint)left));
            if (b.K is ulong right) singles.SuggestEndpoint(a, BitConverter.UInt32BitsToSingle((uint)right));
        }
        RatioComparison(kind, a, b, c.Smt, expression);
        // Both operands of each division came from signed Int32 values
        // converted exactly to binary64.
        if (kind == "eq" && _integerRatios.TryGetValue(a.Smt, out var x)
            && _integerRatios.TryGetValue(b.Smt, out var y))
        {
            Cond equal = _s.Compare("=", x.Numerator, y.Numerator);
            if (x.Denominator.Smt == y.Denominator.Smt)
            {
                // For d != 0 distinct fractions differ by at least 1/|d|.
                // Nonzero quotients are normal and at most 2^31/|d| in
                // magnitude. Each rounding error is at most 2^-22/|d|,
                // so two different numerators cannot round to one value.
                // With d == 0 only like-signed infinities compare equal.
                Cond Both(string op) => _s.And(_s.Compare(op, x.Numerator, ZeroIndex),
                    _s.Compare(op, y.Numerator, ZeroIndex));
                Cond nonzero = _s.NonZero(x.Denominator);
                return _s.Or(_s.And(nonzero, equal),
                    _s.And(_s.Not(nonzero), _s.Or(Both("bvsgt"), Both("bvslt"))));
            }
            // With different divisors, retain IEEE equality for e.g. 1/3 and 2/6.
            Cond same = _s.And(equal, _s.Compare("=", x.Denominator, y.Denominator));
            return _s.Or(_s.And(same, _s.NonZero(x.Denominator)), c);
        }
        return NumericCalls.NegateRelation(op, kind) ? _s.Not(c) : c;
    }

    bool SingleToInt32Bits(Callee callee) =>
        !callee.HasThis && callee.Key == World.SingleBitsKey && world.FrameworkCoreVersion != null &&
        callee.Def is { } method && method.M == world.Types.GetValueOrDefault("System.Object")?.M;

    // These predicates read the operand's bits. Their framework bodies
    // may use intrinsics for which WritesMemory has no IL to inspect.
    static bool FloatPredicate(Callee callee)
        => callee.Sig.ParameterTypes is [var arg] && NumericCalls.FloatTest(callee.Sig.ReturnType == "Boolean", arg,
               callee.Key.StartsWith("System.Single::", StringComparison.Ordinal)
               || callee.Key.StartsWith("System.Double::", StringComparison.Ordinal)
               || callee.Key.StartsWith("System.Half::", StringComparison.Ordinal), MethodName(callee.Key));

    Val FloatCall(Callee callee, string name, string type, Val? a, Val? b, State st, Frame f, int pc)
    {
        var unsupported = new Unsupported("a call to " + callee.Key);
        if (a is { Width: 64, Number: NumberKind.Float } && !callee.HasThis && !UsesZeroCore())
        {
            if (callee.Key == "System.Math::Sign(Double)Int32")
            {
                RequireFrameworkMember(callee);
                string value = FP(a);
                NumericGuard(st, _s.Name($"(not (fp.isNaN {value}))"), "Math.Sign of NaN", f, pc, "System.ArithmeticException");
                return _s.Ite(_s.Name($"(fp.isZero {value})"), ZeroIndex,
                    _s.Ite(_s.Name($"(fp.isNegative {value})"), Smt.Const(uint.MaxValue, 32), OneIndex));
            }
            if (callee.Key == "System.Math::Round(Double,Int32)Double" && b is { Width: 32 })
            {
                RequireFrameworkMember(callee);
                NumericGuard(st, _s.Compare("bvule", b, Smt.Const(15, 32)), "Math.Round digits outside 0..15", f, pc,
                    "System.ArgumentOutOfRangeException");
                if (st.Path.K == false) return a;
                if (a.K is not ulong bits || b.K is not (<= 15))
                    throw new Unsupported("Math.Round(double, int) needs constant arguments. Consider decimal for base-10 rounding");
                return FloatBits(BitConverter.DoubleToUInt64Bits(Math.Round(BitConverter.UInt64BitsToDouble(bits), (int)b.K.Value)), 64);
            }
        }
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
            if (FloatRules.ConversionOperator(name))
            {
                Slot to = SlotOf(callee.Sig.ReturnType), from = SlotOf(callee.Sig.ParameterTypes[0]);
                if (from.Bits > 64 || to.Bits > 64) throw unsupported;
                if (to.Number == NumberKind.Float)
                    return ToFloat(a.Number == NumberKind.Float ? a : ToFloat(a, 32, !from.Signed), to.Bits);
                return FloatToInteger(a, to.Bits, to.Signed, to.StackWidth, st, f, pc, name == "op_CheckedExplicit");
            }
        }
        if (a == null || !FloatRules.ValidOperands(a.Number == NumberKind.Float, a.Width, b != null,
            b?.Number == NumberKind.Float, b?.Width ?? 0))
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
            string op = NumericCalls.FloatBinary(name);
            if (op.Length != 0)
                return NumericCalls.Arithmetic(op) ? FloatArithmetic(op, a, b) : _s.FromCond(FloatCompare(op, a, b));
            Cond Eq() => FloatCompare("=", a, b);
            return name switch
            {
                "op_Equality" => _s.FromCond(Eq()),
                "op_Inequality" => _s.FromCond(_s.Not(Eq())),
                "Equals" => Is($"(or (fp.eq {x} {FP(b)}) (and (fp.isNaN {x}) (fp.isNaN {FP(b)})))"),
                _ => throw unsupported
            };
        }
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
            "Abs" => _s.Binary("bvand", a, Smt.Const(NumericCalls.FloatMask(a.Width, sign: false), a.Width)) with { Number = NumberKind.Float },
            "Sqrt" when a.Width != 16 => FloatResult($"(fp.sqrt RNE {x})", a.Width),
            "op_Increment" => FloatArithmetic("bvadd", a, ToFloat(Smt.Const(1, 32), a.Width)),
            "op_Decrement" => FloatArithmetic("bvsub", a, ToFloat(Smt.Const(1, 32), a.Width)),
            "op_UnaryNegation" => FloatNegate(a),
            "op_UnaryPlus" => a,
            _ => throw unsupported
        };
    }
}
