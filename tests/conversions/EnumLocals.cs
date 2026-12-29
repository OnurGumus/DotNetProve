using System.Reflection.Metadata;

static class EnumLocals
{
    static int Width(int opcode)
    {
        var code = (ILOpCode)opcode;
        return code switch { ILOpCode.Ldc_i4 => 4, ILOpCode.Ldc_i8 => 8, ILOpCode.Ldarg_s => 1, _ => 0 };
    }

    [Prove] static bool Operand(int opcode) => Width(opcode) is 0 or 1 or 4 or 8;
    [ProveFails("returns false")] static bool WrongOperand() => Width((int)ILOpCode.Ldc_i8) == 4;
}
