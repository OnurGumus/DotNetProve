using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // The native contract supplies valid method tables. Check that the
    // managed helpers actually read their flags and reference descriptors.
    void CheckCopyLayout(Module core)
    {
        AllocationCode Flags(string getter, int mask)
        {
            var code = new AllocationCode(this, core, TypeInfo + getter);
            code.Ops(Ldarg_0);
            code.Field(Ldfld, TypeInfo + "_flags");
            code.Operand(Ldc_i4, mask);
            code.Ops(And);
            return code;
        }

        var c = Flags("get_HasPointers()Boolean", 0x01000000);
        c.Ops(Ldc_i4_0, Cgt_un, Ret);
        c.End();

        c = Flags("get_RequiresAlign8()Boolean", int.MinValue | 0x1000);
        c.Operand(Ldc_i4, 0x1000);
        c.Ops(Ceq, Ret);
        c.End();

        const string parameterized = "get_IsParameterized()Boolean";
        const string kind = "get_ElementTypeKind()UInt32";
        c = Flags(parameterized, 0x30000);
        c.Operand(Ldc_i4, 0x20000);
        c.Ops(Ceq, Ret);
        c.End();

        c = Flags(kind, 0x7c000000);
        c.Operand(Ldc_i4_s, 26);
        c.Ops(Shr_un, Ret);
        c.End();

        c = new(this, core, TypeInfo + "get_IsValueType()Boolean");
        c.Ops(Ldarg_0);
        c.Core(TypeInfo + parameterized);
        int reference = c.Jump(Brtrue_s);
        c.Ops(Ldarg_0);
        c.Core(TypeInfo + kind);
        c.Ops(Ldc_i4_2);
        c.Back(Blt_un_s, reference);
        c.Ops(Ldarg_0);
        c.Core(TypeInfo + kind);
        c.Operand(Ldc_i4_s, 18);
        c.Ops(Cgt_un, Ldc_i4_0, Ceq, Ret);
        c.At(reference);
        c.Ops(Ldc_i4_0, Ret);
        c.End();

        c = new(this, core, TypeInfo + "get_BaseType()Internal.Runtime.MethodTable*");
        c.Ops(Ldarg_0);
        c.Core(TypeInfo + parameterized);
        int noBase = c.Jump(Brtrue_s);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, TypeInfo + "_relatedType");
        c.Ops(Ret);
        c.At(noBase);
        c.Ops(Ldc_i4_0, Conv_u, Ret);
        c.End();

        CheckCopyDescriptors(core);
    }

    void CheckCopyDescriptors(Module core)
    {
        const string start = TypeInfo + "get_Start()Byte*";
        var c = new AllocationCode(this, core, start);
        c.Ops(Ldarg_0);
        c.Core("System.Runtime.CompilerServices.Unsafe::AsPointer(!!0&)Void*`1", "Internal.Runtime.MethodTable");
        c.Ops(Ret);
        c.End();

        // The signed series count is one native word before the table.
        c = new(this, core, TypeInfo + "get_GCSeriesCount()IntPtr");
        c.Ops(Ldarg_0);
        c.Core(start);
        c.Ops(Ldc_i4_m1, Conv_i);
        c.Word();
        c.Ops(Mul, Add, Ldind_i, Ret);
        c.End();

        void PairIndex(int offset)
        {
            c.Ops(Ldarg_0);
            c.Core(start);
            // The instruction reader retains the raw byte of ldc.i4.s.
            c.Operand(Ldc_i4_s, unchecked((byte)offset));
            c.Ops(Ldc_i4_2, Ldarg_1, Mul, Sub, Conv_i);
        }

        // Each series is a pair of native words, in reverse order.
        foreach (var (name, offset) in new[] { ("GCSeriesSize", -3), ("GCSeriesOffset", -2) })
        {
            c = new(this, core, TypeInfo + name + "(Int32)IntPtr");
            PairIndex(offset);
            c.Word();
            c.Ops(Mul, Add, Ldind_i, Ret);
            c.End();
        }

        // Repeating array patterns pack a pointer count and skip into
        // one word. Require the correct half-word load on both targets.
        foreach (var (name, offset) in new[] { ("GCPatternPointers", -6), ("GCPatternSkip", -5) })
        {
            c = new(this, core, TypeInfo + name + "(Int32)UIntPtr");
            c.Word();
            c.Ops(Ldc_i4_8);
            int wide = c.Jump(Beq_s);
            PairIndex(offset);
            c.Ops(Ldc_i4_2, Mul, Add, Ldind_u2);
            int done = c.Jump(Br_s);
            c.At(wide);
            PairIndex(offset);
            c.Ops(Ldc_i4_4, Mul, Add, Ldind_u4);
            c.At(done);
            c.Ops(Conv_u, Ret);
            c.End();
        }
    }
}
