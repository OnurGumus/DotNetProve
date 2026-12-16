using System;
using System.Reflection.Emit;

static class SemanticsChecks
{
    static void Check(bool ok, string rule)
    {
        if (!ok) throw new Exception($"Unexpected result for {rule}");
    }

    public static void Run()
    {
        // Compare metadata opcodes with the independent Reflection.Emit tables.
        foreach (var field in typeof(OpCodes).GetFields())
        {
            if (field.GetValue(null) is not OpCode code) continue;
            int op = (ushort)code.Value;
            Check(InstructionSemantics.ShortBranch(op) == (code.OperandType == OperandType.ShortInlineBrTarget), field.Name);
            if (code.FlowControl != FlowControl.Cond_Branch || code.StackBehaviourPop != StackBehaviour.Pop1_pop1) continue;
            string name = code.Name!.Replace(".s", "");
            string expected = name is "beq" or "bne.un" ? "=" : (name.EndsWith(".un") ? "bvu" : "bvs") + name.Substring(1, 2);
            Check(InstructionSemantics.BranchOperator(op) == expected, field.Name);
            Check(InstructionSemantics.NegatesTest(op) == (name == "bne.un"), field.Name);
        }

        bool?[] values = [false, true, null];
        foreach (bool? a in values)
        foreach (bool? b in values)
        {
            bool? Fold(BooleanFold fold, bool constant) => fold switch
            {
                BooleanFold.Constant => constant, BooleanFold.Left => a, BooleanFold.Right => b, _ => null
            };
            Check(Fold(SymbolicRules.FoldAnd(a == false, b == false, a == true, b == true), false) == (a & b), "and");
            Check(Fold(SymbolicRules.FoldOr(a == false, b == false, a == true, b == true), true) == (a | b), "or");
        }

        for (int i = 0; i <= ushort.MaxValue; i++)
        {
            Half h = BitConverter.UInt16BitsToHalf((ushort)i);
            Check(Half.IsNegative(h) == (((ulong)i & NumericModel.SignMask(16)) != 0), "Half sign");
            ulong quiet = NumericModel.QuietNaNMask(16);
            Check((((ulong)i & quiet) == quiet) == (Half.IsNaN(h) && (i & 512) != 0), "Half quiet NaN");
        }
        Check(float.IsNaN(BitConverter.UInt32BitsToSingle((uint)NumericModel.QuietNaNMask(32))), "Single NaN");
        Check(double.IsNaN(BitConverter.UInt64BitsToDouble(NumericModel.QuietNaNMask(64))), "Double NaN");

        Check(InitializerRules.FitsSection(int.MaxValue, int.MaxValue - 1, 2, 1, 1), "last byte");
        Check(!InitializerRules.FitsSection(int.MaxValue, int.MinValue, int.MaxValue, 1, 1), "offset overflow");
        Check(!InitializerRules.FitsSection(5, 6, 3, 1, 1), "before section");
        Check(!InitializerRules.FitsSection(5, 5, 3, 2, 3), "truncated block");
        Check(InitializerRules.Split(0, int.MaxValue) == int.MaxValue / 2, "large split");
        Check(InitializerRules.Split(int.MaxValue - 2, 2) == int.MaxValue - 1, "last split");

        Check(TableRules.Capacity(true, true, 8) == 2, "Boolean keys");
        Check(TableRules.Capacity(true, false, 30) == 1073741824, "30-bit keys");
        Check(TableRules.Capacity(true, false, 31) == 0, "31-bit keys");
        long keys = 1;
        for (int bits = 0; bits <= 64; bits++)
        {
            Check(TableRules.CountLimit(false, false, bits) == int.MaxValue, "non-scalar count bound");
            Check(TableRules.CountLimit(true, true, bits) == 2, "Boolean count bound");
            Check(TableRules.CountLimit(true, false, bits) == keys, "integer count bound");
            keys = Math.Min(int.MaxValue, 2 * keys);
        }
        foreach (string op in new[] { "Add", "TryAdd", "set_Item", "TryGetValue" })
        {
            Check(!TableRules.KeyOperation(op, 1, true), op);
            Check(TableRules.KeyOperation(op, 2, true), op);
        }
        Check(TableRules.KeyOperation("Add", 1, false), "set insertion");
        Check(!TableRules.ReadsValue("Remove", 1) && TableRules.ReadsValue("Remove", 2), "remove overloads");
        Check(CandidateRules.InputType("String", true) && !CandidateRules.InputType("String", false), "discovery");
        Check(PrimitiveRules.IntegerStackWidth(16, true) == 16 && PrimitiveRules.IntegerStackWidth(16, false) == 32,
            "native vs fixed width");
        Check(PrimitiveRules.FixedBytes("Boolean") == 1 && PrimitiveRules.FixedBytes("Char") == 2, "storage");
        Console.WriteLine("ok   self instruction semantics, numeric model, initializer and table rules");
    }
}
