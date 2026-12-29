using System.Collections.Immutable;
using System.Numerics;

sealed partial class Proof
{
    // A decimal value is an integer number of 10^-28 units. This identifies
    // 1.0 with 1.00 and both signs of zero. Operations observing the encoding
    // (GetBits, Scale, IsNegative, raw memory) must not use this model.
    static readonly BigInteger Unit = BigInteger.Pow(10, 28);
    static readonly BigInteger MaxCoefficient = (BigInteger.One << 96) - 1;
    static readonly BigInteger MaxUnits = MaxCoefficient * Unit;

    Val FreshDecimal(string name)
    {
        _s.MixedTheory = true;
        _s.Defs.Append($"(declare-const {name} Int)\n");
        string mag = $"(abs {name})";
        _s.Defs.Append($"(assert (<= {mag} {MaxUnits}))\n");
        // Beyond each coefficient limit one more trailing zero is required.
        for (BigInteger p = 1; p < Unit; p *= 10)
            _s.Defs.Append($"(assert (=> (> {mag} {MaxCoefficient * p}) (= (mod {name} {p * 10}) 0)))\n");
        return new(name, 128, null, Number: NumberKind.Decimal);
    }

    static string ShowDecimal(BigInteger units)
    {
        string digits = BigInteger.Abs(units).ToString().PadLeft(29, '0');
        return (units.Sign < 0 ? "-" : "") + (digits[..^28] + "." + digits[^28..]).TrimEnd('0').TrimEnd('.');
    }

    // In logical memory only: a 96-bit magnitude,
    // the number of trailing zeros omitted (0..28) and a sign. Every bit
    // pattern, including unconstrained field memory, denotes a valid value.
    static string ShowPackedDecimal(BigInteger v)
    {
        int power = NumericModel.PackedPower((uint)((v >> 96) & uint.MaxValue));
        return ShowDecimal((v >> 127 == 0 ? 1 : -1) * (v & MaxCoefficient) * BigInteger.Pow(10, power));
    }

    // Avoid an Int -> bytes -> Int round trip when summing stored amounts.
    // Each write gets a distinct version, even through aliases. Follow only
    // full decimal stores at known disjoint addresses.
    readonly Dictionary<string, (string Previous, Val Offset, Val Value)> _storedDecimals = new();

    Val LoadScalar(ImmutableDictionary<int, string> memory, RefV at, Slot slot)
    {
        if (slot.Number == NumberKind.Decimal && _inInvariant == 0 && memory.TryGetValue(at.Mem, out string? version))
            while (_storedDecimals.TryGetValue(version, out var store))
            {
                if (store.Offset.Smt == at.Offset.Smt) return store.Value;
                if (store.Offset.K is not ulong a || at.Offset.K is not ulong b
                    || MemoryRanges.DecimalOverlap(a, b))
                    break;
                version = store.Previous;
            }
        Val value = ReadScalar(LoadMem(memory, at, slot.Bits / 8), slot);
        if (_storedCalendars.Count != 0 && slot.Type is DateOnlyType or "System.DateTime"
            && memory.TryGetValue(at.Mem, out var versionOfDate)
            && _storedCalendars.TryGetValue((versionOfDate, at.Offset.Smt, slot.Bits), out var calendar))
            value = value with { Calendar = calendar };
        if (_storedPresence.Count != 0 && memory.TryGetValue(at.Mem, out string? versionOfNullable)
            && _storedPresence.TryGetValue((versionOfNullable, at.Offset.Smt, slot.Bits), out var present))
            return value with { NullablePresence = present };
        if (slot.Type == OffsetType && memory.TryGetValue(at.Mem, out string? stored)
            && _storedOffsets.TryGetValue(stored, out var date) && date.Address.Smt == at.Offset.Smt)
            return value with { OffsetTicks = date.Offset };
        return value;
    }

    Val PackDecimal(Val v)
    {
        string mag = _s.Term("Int", $"(abs {v})");
        string packed = "0";
        for (int i = 28; i >= 0; i--)
        {
            BigInteger p = BigInteger.Pow(10, i);
            packed = $"(ite (<= {mag} {MaxCoefficient * p}) (+ {new BigInteger(i) << 96} (div {mag} {p})) {packed})";
        }
        return _s.Name($"(concat (ite (< {v} 0) #b1 #b0) ((_ int2bv 127) {packed}))", 128);
    }

    readonly HashSet<string> _decimalLoads = new();

    Val UnpackDecimal(Val bits)
    {
        if (_indices.Count == 0 && _decimalLoads.Count < 8) _decimalLoads.Add(bits.Smt);
        string mag = _s.Term("Int", $"(bv2int ((_ extract 95 0) {bits}))");
        string power = $"((_ extract 100 96) {bits})";
        string value = $"(* {mag} {Unit})";
        for (int i = 27; i >= 0; i--)
            value = $"(ite (= {power} (_ bv{i} 5)) (* {mag} {BigInteger.Pow(10, i)}) {value})";
        return _s.DecimalValue($"(* (ite (= ((_ extract 127 127) {bits}) #b1) (- 1) 1) {value})");
    }

    static bool DecimalComparison(Callee c) =>
        c.Key.StartsWith("System.Decimal::", StringComparison.Ordinal)
        && NumericCalls.DecimalTest(c.HasThis, c.ReferencedAssembly ?? "",
            c.Sig.ParameterTypes is ["System.Decimal", "System.Decimal"], c.Sig.ReturnType == "Boolean", MethodName(c.Key));

    Val? DecimalConstant(string field) => field switch
    {
        "System.Decimal::Zero" => _s.DecimalValue("0"),
        "System.Decimal::One" => _s.DecimalValue($"{Unit}"),
        "System.Decimal::MinusOne" => _s.DecimalValue($"(- {Unit})"),
        "System.Decimal::MaxValue" => _s.DecimalValue($"{MaxUnits}"),
        "System.Decimal::MinValue" => _s.DecimalValue($"(- {MaxUnits})"),
        _ => null
    };

    // F# emits Convert.ToDecimal for the same conversion for which
    // C# emits Decimal.op_Implicit. Limit it to integral overloads.
    static bool ConvertsIntegerToDecimal(Callee c) => c.Sig.ParameterTypes is [var type]
        && NumericCalls.ConvertDecimal(c.HasThis, c.Sig.ReturnType == "System.Decimal", type, Short(c.Key));

    // Whole literals suggest candidates for sum bounds. Each candidate
    // still needs a proof for an arbitrary element of the actual list.
    readonly SortedSet<BigInteger> _sumCandidates = new() { 0 };
    readonly Dictionary<string, BigInteger> _integerBounds = new();

    Val IntegerDecimal(Val v, string type)
    {
        int input = NumericCalls.DecimalInput(type);
        if (input == 0)
            throw new Unsupported("decimal conversion from " + type);
        if (v.K is ulong k) _sumCandidates.Add(k * Unit);
        string integer = $"(bv2int {v})";
        if (input < 0)
            integer = $"(ite (bvslt {v} (_ bv0 {v.Width})) (- {integer} {BigInteger.One << v.Width}) {integer})";
        Val result = _s.DecimalValue($"(* {Unit} {integer})");
        _integerBounds[result.Smt] = BigInteger.One << v.Width;
        return result;
    }

    Val DecimalConstructor(Callee callee, State st, Frame f, int pc)
    {
        var parameters = callee.Sig.ParameterTypes;
        if (parameters.Length == 1)
            return IntegerDecimal(PopNumber(st), parameters[0]);
        if (!parameters.SequenceEqual(["Int32", "Int32", "Int32", "Boolean", "Byte"]))
            throw new Unsupported("a call to " + callee.Key);
        Val scale = PopNumber(st), neg = PopNumber(st), hi = PopNumber(st), mid = PopNumber(st), lo = PopNumber(st);
        NumericGuard(st, _s.Compare("bvule", scale, Smt.Const(28, scale.Width)), "decimal scale exceeds 28", f, pc);
        if (lo.K == 0 && mid.K == 0 && hi.K == 0)
            return new("0", 128, null, Number: NumberKind.Decimal);
        string mag = _s.Term("Int", $"(bv2int (concat {hi} {mid} {lo}))");
        string value = mag;
        for (int i = 27; i >= 0; i--)
            value = $"(ite (= {scale} (_ bv{i} 32)) (* {mag} {BigInteger.Pow(10, 28 - i)}) {value})";
        Val result = _s.DecimalValue($"(* (ite {_s.NonZero(neg).Smt} (- 1) 1) {value})");
        if (lo.K is ulong l && mid.K is ulong m && hi.K is ulong h && scale.K is ulong s && s <= 28)
        {
            BigInteger magnitude = (((BigInteger)h << 64) + (m << 32) + l) * BigInteger.Pow(10, 28 - (int)s);
            if (magnitude % Unit == 0)
            {
                _sumCandidates.Add(magnitude);
                _integerBounds[result.Smt] = magnitude / Unit;
            }
        }
        return result;
    }

    // Round a non-negative numerator to an even coefficient on ties.
    static string RoundEven(string mag, string divisor) =>
        $"(let ((q (div {mag} {divisor})) (r (* 2 (mod {mag} {divisor})))) " +
        $"(ite (or (> r {divisor}) (and (= r {divisor}) (= (mod q 2) 1))) (+ q 1) q))";

    Val RoundDigits(Val a, Val? digits, State st, Frame f, int pc)
    {
        if (digits is { K: null })
            throw new Unsupported("decimal rounding with a variable number of digits");
        int power = NumericModel.DecimalPower(digits?.K ?? 0);
        if (power < 0)
        {
            NumericGuard(st, Cond.False, "decimal rounding digits outside 0..28", f, pc);
            return a;
        }
        BigInteger p = BigInteger.Pow(10, power);
        string rounded = RoundEven($"(abs {a})", p.ToString());
        return _s.DecimalValue($"(* (ite (< {a} 0) (- {p}) {p}) {rounded})");
    }

    Val DecimalInteger(Val a, string target, State st, Frame f, int pc)
    {
        if (NumericCalls.DecimalBits(target) == 0)
            throw new Unsupported("decimal conversion to " + target);
        Slot slot = ScalarSlot(target);
        BigInteger limit = BigInteger.One + NumericCalls.DecimalMaximum(target);
        string x = _s.Term("Int", $"(* (ite (< {a} 0) (- 1) 1) (div (abs {a}) {Unit}))");
        string min = slot.Signed ? $"(- {limit})" : "0";
        NumericGuard(st, _s.Name($"(and (<= {min} {x}) (< {x} {limit}))"), "overflows (decimal conversion)", f, pc, "System.OverflowException");
        return _s.Name($"((_ int2bv {slot.StackWidth}) {x})", slot.StackWidth);
    }

    // Round the exact ratio n/d (in units, d positive) to the finest
    // scale whose rounded coefficient fits. At MaxCoefficient + 0.5 a tie
    // goes up because the maximum is odd. If even scale 0 fails, .NET throws.
    Val DecimalRound(string n, string d, State st, Frame f, int pc)
    {
        string signed = _s.Term("Int", n);
        string mag = _s.Term("Int", $"(abs {signed})");
        string Fits(BigInteger p) => $"(< (* 2 {mag}) (* {(2 * MaxCoefficient + 1) * p} {d}))";
        NumericGuard(st, _s.Name(Fits(Unit)), "overflows (decimal arithmetic)", f, pc, "System.OverflowException");
        string result = "0";
        for (BigInteger p = Unit; p >= 1; p /= 10)
        {
            // Keep constant divisors constant for Z3's linear arithmetic.
            string divisor = $"(* {p} {d})";
            result = $"(ite {Fits(p)} (* {p} {RoundEven(mag, divisor)}) {result})";
        }
        return _s.DecimalValue($"(* (ite (< {signed} 0) (- 1) 1) {result})");
    }

    Val DecimalCall(Callee callee, string name, Val? a, Val? b, State st, Frame f, int pc)
    {
        name = EditedOperator(f, pc, name);
        var unsupported = new Unsupported("a call to " + callee.Key);
        if (name == "op_Implicit")
            return IntegerDecimal(a ?? throw unsupported, callee.Sig.ParameterTypes[0]);
        if (a?.Number != NumberKind.Decimal)
            throw unsupported;
        if (NumericCalls.RoundOverload(name, b != null, callee.Sig.ParameterTypes.Length == 2 ? callee.Sig.ParameterTypes[1] : ""))
            return RoundDigits(a, b, st, f, pc);
        if (b != null && b.Number != NumberKind.Decimal)
            throw unsupported;
        Val Bool(string expr) => _s.FromCond(_s.Name(expr));
        if (b is null)
            return name switch
            {
                "op_Explicit" or "ToInt32" or "ToUInt32" or "ToInt64" or "ToUInt64"
                    => DecimalInteger(a, callee.Sig.ReturnType, st, f, pc),
                "Truncate" => _s.DecimalValue($"(* (ite (< {a} 0) (- {Unit}) {Unit}) (div (abs {a}) {Unit}))"),
                "Floor" => _s.DecimalValue($"(* {Unit} (div {a} {Unit}))"),
                "Ceiling" => _s.DecimalValue($"(* (- {Unit}) (div (- {a}) {Unit}))"),
                "Negate" or "op_UnaryNegation" => _s.DecimalValue($"(- {a})"),
                "op_UnaryPlus" => a,
                "Abs" => _s.DecimalValue($"(abs {a})"),
                "op_Increment" => DecimalRound($"(+ {a} {Unit})", "1", st, f, pc),
                "op_Decrement" => DecimalRound($"(- {a} {Unit})", "1", st, f, pc),
                "IsZero" => Bool($"(= {a} 0)"),
                _ => throw unsupported
            };
        if (NumericModel.DecimalDivisor(name))
            NumericGuard(st, _s.Name($"(distinct {b} 0)"), "divides by zero", f, pc, "System.DivideByZeroException");
        // Common exact cases avoid asking the solver to rediscover the
        // decimal input constraints through all 29 rounding scales.
        Val Product()
        {
            // A list length times a whole literal often fits at scale zero.
            if (_integerBounds.TryGetValue(a.Smt, out var x) && _integerBounds.TryGetValue(b.Smt, out var y)
                && x * y <= MaxCoefficient)
                return _s.DecimalValue($"(div (* {a} {b}) {Unit})");
            Val rounded = DecimalRound($"(* {a} {b})", Unit.ToString(), st, f, pc);
            return _s.DecimalValue($"(ite (= {b} {Unit}) {a} (ite (= {a} {Unit}) {b} {rounded}))");
        }
        Val Quotient()
        {
            Val rounded = DecimalRound($"(* {a} (ite (< {b} 0) (- {Unit}) {Unit}))", $"(abs {b})", st, f, pc);
            return _s.DecimalValue($"(ite (= {b} {Unit}) {a} (ite (= {a} {b}) {Unit} {rounded}))");
        }
        return name switch
        {
            "op_Equality" or "Equals" => Bool($"(= {a} {b})"),
            "op_Inequality" => Bool($"(distinct {a} {b})"),
            "op_LessThan" => Bool($"(< {a} {b})"),
            "op_LessThanOrEqual" => Bool($"(<= {a} {b})"),
            "op_GreaterThan" => Bool($"(> {a} {b})"),
            "op_GreaterThanOrEqual" => Bool($"(>= {a} {b})"),
            "Min" => _s.DecimalValue($"(ite (< {a} {b}) {a} {b})"),
            "Max" => _s.DecimalValue($"(ite (> {a} {b}) {a} {b})"),
            "Compare" or "CompareTo" => _s.Name($"(ite (< {a} {b}) #xffffffff (ite (= {a} {b}) #x00000000 #x00000001))", 32),
            "op_Addition" or "Add" when a.Smt == "0" => b,
            "op_Addition" or "Add" => DecimalRound($"(+ {a} {b})", "1", st, f, pc),
            "op_Subtraction" or "Subtract" when a.Smt == "0" => _s.DecimalValue($"(- {b})"),
            "op_Subtraction" or "Subtract" => DecimalRound($"(- {a} {b})", "1", st, f, pc),
            "op_Multiply" or "Multiply" => Product(),
            "op_Division" or "Divide" => Quotient(),
            "op_Modulus" or "Remainder" => _s.DecimalValue($"(* (ite (< {a} 0) (- 1) 1) (mod (abs {a}) (abs {b})))"),
            _ => throw unsupported
        };
    }
}
