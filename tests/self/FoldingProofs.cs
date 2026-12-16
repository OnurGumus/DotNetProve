#if SELF_PROOF
using static System.Reflection.Metadata.ILOpCode;

static partial class CallerProofs
{
    // A false flag means unknown, so even 0 / x must retain its divisor.
    [Prove]
    public static bool ZeroOperand(int code, bool leftZero, bool rightZero)
    {
        Prove.Assume(code >= (int)Add && code <= (int)Xor);
        string op = InstructionSemantics.BinaryOperator(code);
        var fold = ConstantBits.FoldZero(op, leftZero, rightZero);
        if (!leftZero && !rightZero) return fold == ZeroFold.None;
        if (code == (int)And || code == (int)Mul) return fold == ZeroFold.Zero;
        if (code == (int)Add || code == (int)Or || code == (int)Xor)
            return fold == (rightZero ? ZeroFold.Left : ZeroFold.Right);
        return fold == ZeroFold.None;
    }

    // Follow a single output bit to its source. Compare before adding the
    // count so even ulong.MaxValue cannot wrap back into the input word.
    [Prove]
    public static bool ShiftBit(int code, ulong x, ulong count, int width, int bit)
    {
        Prove.Assume(code >= (int)Shl && code <= (int)Shr_un);
        Prove.Assume(width >= 1 && width <= 64 && bit >= 0 && bit < width);
        string op = InstructionSemantics.ShiftOperator(code);
        ulong shifted = ConstantEvaluator.Shift(x, count, width, op);
        bool actual = ((shifted >> bit) & 1) != 0;
        if (code == (int)Shl)
        {
            if (count > (ulong)bit) return !actual;
            return actual == (((x >> (bit - (int)count)) & 1) != 0);
        }
        if (count >= (ulong)(width - bit))
            return actual == (code == (int)Shr && ((x >> (width - 1)) & 1) != 0);
        return actual == (((x >> (bit + (int)count)) & 1) != 0);
    }

    [Prove]
    public static bool BitwiseInstruction(int code, ulong x, ulong y)
    {
        Prove.Assume(code >= (int)And && code <= (int)Xor);
        ulong result = WordOperations.Bitwise(x, y, InstructionSemantics.BinaryOperator(code));
        return result == (code == (int)And ? x & y : code == (int)Or ? x | y : x ^ y);
    }

    [Prove]
    public static bool DivisionGuards(int code)
    {
        Prove.Assume(code >= (int)Add && code <= (int)Xor);
        int checks = InstructionSemantics.DivisionChecks(code);
        string op = InstructionSemantics.BinaryOperator(code);
        if (code == (int)Div || code == (int)Rem)
            return checks == 2 && op == (code == (int)Div ? "bvsdiv" : "bvsrem");
        if (code == (int)Div_un || code == (int)Rem_un)
            return checks == 1 && op == (code == (int)Div_un ? "bvudiv" : "bvurem");
        return checks == 0;
    }

    [Prove]
    public static bool ZeroDividend(ulong divisor, int width, bool remainder)
    {
        Prove.Assume(width >= 1 && width <= 64);
        bool safe = ConstantBits.CanFoldSignedDivision(0, divisor, width);
        if ((divisor & ConstantBits.Mask(width)) == 0) return !safe;
        return safe && WordOperations.DivideWords(0, divisor, width, remainder) == 0;
    }

    [Prove]
    public static bool DivideByOneOrTwo(ulong x, bool halve, bool remainder)
    {
        ulong result = WordOperations.UnsignedDivision(x, halve ? 2UL : 1UL, remainder);
        if (halve) return result == (remainder ? x & 1 : x >> 1);
        return result == (remainder ? 0UL : x);
    }

    [Prove]
    public static bool CheckedInstruction(int code)
    {
        Prove.Assume(code >= (int)Add_ovf && code <= (int)Sub_ovf_un);
        bool signed = InstructionSemantics.CheckedSigned(code);
        string op = InstructionSemantics.CheckedOperator(code);
        if (signed != (code == (int)Add_ovf || code == (int)Mul_ovf || code == (int)Sub_ovf)) return false;
        if (code == (int)Add_ovf || code == (int)Add_ovf_un) return op == "add";
        if (code == (int)Sub_ovf || code == (int)Sub_ovf_un) return op == "sub";
        return op == "mul";
    }

    // Producing a Boolean and testing it must agree with branching directly.
    [Prove]
    public static bool ComparisonInstruction(int code)
    {
        Prove.Assume(code >= (int)Ceq && code <= (int)Clt_un);
        int branch = code == (int)Ceq ? (int)Beq : code == (int)Cgt ? (int)Bgt :
            code == (int)Cgt_un ? (int)Bgt_un : code == (int)Clt ? (int)Blt : (int)Blt_un;
        return InstructionSemantics.ComparisonOperator(code) == InstructionSemantics.BranchOperator(branch);
    }
}
#endif
