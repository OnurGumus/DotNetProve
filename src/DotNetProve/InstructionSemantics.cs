using System.Diagnostics.Contracts;
using static System.Reflection.Metadata.ILOpCode;

// The contracts use ECMA-335 encodings. The interpreter uses opcode names.
[Pure]
static class InstructionSemantics
{
    public static string BinaryOperator(int op)
    {
        Contract.Requires(op >= 0x58 && op <= 0x61);
        Contract.Ensures(Contract.Result<string>() == (op == 0x58 ? "bvadd" : op == 0x59 ? "bvsub" :
            op == 0x5a ? "bvmul" : op == 0x5b ? "bvsdiv" : op == 0x5c ? "bvudiv" : op == 0x5d ? "bvsrem" :
            op == 0x5e ? "bvurem" : op == 0x5f ? "bvand" : op == 0x60 ? "bvor" : "bvxor"));
        return op switch
        {
            (int)Add => "bvadd", (int)Sub => "bvsub", (int)Mul => "bvmul",
            (int)Div => "bvsdiv", (int)Div_un => "bvudiv",
            (int)Rem => "bvsrem", (int)Rem_un => "bvurem",
            (int)And => "bvand", (int)Or => "bvor", _ => "bvxor"
        };
    }

    // Both division and remainder require a nonzero divisor. Only the
    // signed forms must also exclude the minimum value divided by -1.
    public static int DivisionChecks(int op)
    {
        Contract.Ensures(Contract.Result<int>() ==
            (op == 0x5b || op == 0x5d ? 2 : op == 0x5c || op == 0x5e ? 1 : 0));
        return op switch
        {
            (int)Div or (int)Rem => 2,
            (int)Div_un or (int)Rem_un => 1,
            _ => 0
        };
    }

    public static string ShiftOperator(int op)
    {
        Contract.Requires(op >= 0x62 && op <= 0x64);
        Contract.Ensures(Contract.Result<string>() == (op == 0x62 ? "bvshl" : op == 0x63 ? "bvashr" : "bvlshr"));
        return op == (int)Shr ? "bvashr" : op == (int)Shr_un ? "bvlshr" : "bvshl";
    }

    public static bool CheckedSigned(int op)
    {
        Contract.Requires(op >= 0xd6 && op <= 0xdb);
        Contract.Ensures(Contract.Result<bool>() == ((op & 1) == 0));
        return op is (int)Add_ovf or (int)Sub_ovf or (int)Mul_ovf;
    }

    public static string CheckedOperator(int op)
    {
        Contract.Requires(op >= 0xd6 && op <= 0xdb);
        Contract.Ensures(Contract.Result<string>() == (op < 0xd8 ? "add" : op < 0xda ? "mul" : "sub"));
        return op is (int)Add_ovf or (int)Add_ovf_un ? "add" :
            op is (int)Sub_ovf or (int)Sub_ovf_un ? "sub" : "mul";
    }

    public static string ComparisonOperator(int op)
    {
        Contract.Requires(op >= 0xfe01 && op <= 0xfe05);
        Contract.Ensures(Contract.Result<string>() == (op == 0xfe01 ? "=" : op == 0xfe02 ? "bvsgt" :
            op == 0xfe03 ? "bvugt" : op == 0xfe04 ? "bvslt" : "bvult"));
        return op switch
        {
            (int)Ceq => "=", (int)Cgt => "bvsgt", (int)Clt => "bvslt",
            (int)Cgt_un => "bvugt", _ => "bvult"
        };
    }

    public static bool ShortBranch(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op >= 0x2b && op <= 0x37 || op == 0xde));
        return op is >= (int)Br_s and <= (int)Blt_un_s or (int)Leave_s;
    }

    // The short and long forms of every comparison have identical tests.
    // bne.un negates equality. Other .un comparisons use unsigned order.
    public static string BranchOperator(int op)
    {
        Contract.Requires(op >= 0x2e && op <= 0x37 || op >= 0x3b && op <= 0x44);
        Contract.Ensures(Contract.Result<string>() == (op == 0x2f || op == 0x3c ? "bvsge" :
            op == 0x30 || op == 0x3d ? "bvsgt" : op == 0x31 || op == 0x3e ? "bvsle" :
            op == 0x32 || op == 0x3f ? "bvslt" : op == 0x34 || op == 0x41 ? "bvuge" :
            op == 0x35 || op == 0x42 ? "bvugt" : op == 0x36 || op == 0x43 ? "bvule" :
            op == 0x37 || op == 0x44 ? "bvult" : "="));
        return op switch
        {
            (int)Bge_s or (int)Bge => "bvsge", (int)Bge_un_s or (int)Bge_un => "bvuge",
            (int)Bgt_s or (int)Bgt => "bvsgt", (int)Bgt_un_s or (int)Bgt_un => "bvugt",
            (int)Ble_s or (int)Ble => "bvsle", (int)Ble_un_s or (int)Ble_un => "bvule",
            (int)Blt_s or (int)Blt => "bvslt", (int)Blt_un_s or (int)Blt_un => "bvult",
            _ => "="
        };
    }

    public static bool NegatesTest(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op == 0x2c || op == 0x39 || op == 0x33 || op == 0x40));
        return op is (int)Brfalse or (int)Brfalse_s or (int)Bne_un or (int)Bne_un_s;
    }
}
