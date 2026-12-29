sealed partial class Proof
{
    sealed partial class WeightCheck
    {
        // Abstract a positive integer as a base times a power of two.
        // Retain the exact scale on every arithmetic operand, even after
        // the numerator and denominator locals have been overwritten.
        sealed record Shift(Symbol Base, int Bits);
        int exponent, difference, below, unit, comparison, even;
        readonly HashSet<MethodRef> fractions = [], conversions = [];

        void VerifyFraction(Block body)
        {
            if (!fractions.Add(body.Method)) return;
            phase = Phase.Fraction;
            // All binary64 inputs of this exponent, including subnormals,
            // become integers in [2^52, 2^53) after this exact scaling.
            for (exponent = -1074; exponent <= maxExponent; exponent++)
            {
                var fraction = Execute(body, [Symbol.Input], new object?[body.Locals], 0, body.Code.Count);
                if (fraction is not Ratio { Top: Symbol.Mantissa, Bottom: Shift { Base: Symbol.One } scale } ||
                    scale.Bits != 52 - exponent) throw Bad("binary64 decomposition");
            }
            phase = Phase.Edge;
        }

        void VerifyRounding(Block body)
        {
            if (!conversions.Add(body.Method)) return;
            phase = Phase.Rounding;
            // Each factor is at most 2^1126. For N/D, d = bits(N)-bits(D)
            // gives 2^(d-1) < N/D < 2^(d+1). The aligned comparison selects
            // the binade. Neither the bit lengths nor the exact ratio are
            // otherwise observable. Check both outcomes, all three possible
            // half-unit comparisons, and both parities, even if unreachable.
            int bound = 1126 * edgeLimit;
            for (difference = -bound; difference <= bound; difference++)
                for (below = 0; below <= 1; below++)
                {
                    unit = Math.Max(-1074, difference - below - 52);
                    for (comparison = -1; comparison <= 1; comparison++)
                        for (even = 0; even <= 1; even++)
                        {
                            var answer = Execute(body, [Symbol.Num, Symbol.Den], new object?[body.Locals], 0, body.Code.Count);
                            if (answer is not Symbol.Rounded) throw Bad("nearest binary64");
                        }
                }
            phase = Phase.Answer;
        }

        object Numeric(Callee call, ReadOnlySpan<object> args, object?[] parameters, object?[] locals)
        {
            const string Both = "(" + Big + "," + Big + ")";
            object Read(Address at) => (at.Argument ? parameters : locals)[at.Slot] ?? throw Bad("uninitialized integer");
            switch (call.Key)
            {
                case "System.Math::ILogB(Double)Int32" when phase == Phase.Fraction && args is [Symbol.Input]:
                    return exponent;
                case "System.Math::ScaleB(Double,Int32)Double" when args is [Symbol.Input, int shift] &&
                    phase == Phase.Fraction && shift == 52 - exponent:
                    return Symbol.Mantissa;
                case Big + "::.ctor(Double)Void" when args is [Symbol.Mantissa]:
                    return Symbol.Mantissa;
                case Big + "::op_LeftShift(" + Big + ",Int32)" + Big when
                    args is [Symbol part, int n] && part is Symbol.Num or Symbol.Den or Symbol.One && n is >= 0 and <= 100000:
                    return new Shift(part, n);
                case "System.Math::Max(Int32,Int32)Int32" when args is [int x, int y]:
                    return Math.Max(x, y);
            }
            if (phase != Phase.Rounding) throw Bad(call.Key);
            if (call.Key == Big + "::op_LessThan" + Both + "Boolean" ||
                call.MethodArgs is [Big] && GenericComparison(call) == "bvslt")
            {
                if (args is [Shift { Base: Symbol.Num } a, Shift { Base: Symbol.Den } b] && b.Bits - a.Bits == difference)
                    return below;
                throw Bad("binade comparison");
            }
            switch (call.Key)
            {
                case Big + "::GetBitLength()Int64" when args is [Address length]:
                    return Read(length) switch
                    {
                        Symbol.Num => Symbol.NumLength,
                        Symbol.Den => Symbol.DenLength,
                        _ => throw Bad("bit length")
                    };
                case Big + "::DivRem(" + Big + "," + Big + "," + Big + "&)" + Big when
                    args is [Shift { Base: Symbol.Num } numerator, Shift { Base: Symbol.Den } denominator,
                        Address { Argument: false } remainder] && denominator.Bits - numerator.Bits == unit:
                    // The quotient is below 2^53. Record the divisor together
                    // with the remainder so later comparisons use its units.
                    locals[remainder.Slot] = new Shift(Symbol.Remainder, denominator.Bits);
                    return Symbol.Quotient;
                case Big + "::op_Addition" + Both + Big:
                    if (args is [Shift { Base: Symbol.Remainder } first, Shift second] && first == second)
                        return new Shift(Symbol.Twice, first.Bits);
                    if (args is [Symbol.Quotient, Symbol.One]) return Symbol.Incremented;
                    break;
                case Big + "::CompareTo(" + Big + ")Int32" when args is [Address at, Shift { Base: Symbol.Den } divisor]
                    && Read(at) is Shift { Base: Symbol.Twice } doubled && doubled.Bits == divisor.Bits:
                    return Symbol.Comparison;
                case "System.Math::Sign(Int32)Int32" when args is [Symbol.Comparison]:
                    return comparison;
                case Big + "::get_IsEven()Boolean" when args is [Address q] && Read(q) is Symbol.Quotient:
                    return even;
                case Big + "::op_Explicit(" + Big + ")Double" when args is [Symbol.Quotient or Symbol.Incremented]:
                    return args[0] is Symbol.Quotient ? Symbol.Down : Symbol.Up;
                case "System.Math::ScaleB(Double,Int32)Double" when args is [Symbol.Up or Symbol.Down, int spacing]
                    && spacing == unit:
                    // Conversion through 2^53 is exact. Scaling in units of
                    // the binade (or the minimum subnormal) includes a carry
                    // into the next binade, signed range overflow and zero.
                    if ((args[0] is Symbol.Up) == (comparison > 0 || comparison == 0 && even == 0))
                        return Symbol.Rounded;
                    throw Bad($"ties to even (unit {unit}, comparison {comparison}, even {even})");
            }
            throw Bad(call.Key);
        }
    }
}
