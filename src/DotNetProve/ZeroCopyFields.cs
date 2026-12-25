using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // Outside roots use the same pending list to detect a reference back
    // into the source. Only the copy pass may rewrite fields.
    void CheckCopyQueue(Module m, bool translate)
    {
        var c = new GraphCode(this, m, Graph + (translate ? "Run()Void" : "OutsideReachesSource(IntPtr)Boolean"));
        if (!translate)
        {
            c.Ops(Ldarg_0, Ldarg_1, Ldarg_1);
            c.Invoke(CopyRemember);
            c.Enqueue(Ldarg_1);
        }
        int test = c.Jump(Br_s);
        int pop = c.Pc;
        c.Ops(Ldarg_0);
        c.Tables();
        c.Field(Ldfld, CopyTables + "Pending");
        c.Tables();
        c.Field(Ldflda, CopyTables + "PendingCount");
        c.Ops(Dup, Ldind_i, Ldc_i4_1, Sub, Stloc_0, Ldloc_0, Stind_i, Ldloc_0);
        c.Index();
        c.Ops(Ldind_i, translate ? Ldc_i4_1 : Ldc_i4_0);
        c.Invoke(Graph + "Fields(IntPtr,Boolean)Boolean");
        if (translate) c.Ops(Pop);
        else
        {
            c.Back(Brfalse_s, test);
            c.Ops(Ldc_i4_1, Ret);
        }
        c.At(test);
        c.Tables();
        c.Field(Ldfld, CopyTables + "PendingCount");
        c.Ops(Ldc_i4_0, Conv_i);
        c.Back(Bgt_un_s, pop);
        if (!translate) c.Ops(Ldc_i4_0);
        c.Ops(Ret);
        c.End();
    }

    void CheckCopyFields(Module m)
    {
        var c = new GraphCode(this, m, VisitReference);
        c.Ops(Ldarg_2);
        int inspect = c.Jump(Brfalse_s);
        c.Ops(Ldarg_1, Ldarg_0, Ldarg_1, Ldind_i);
        c.Invoke(TranslateRoot);
        c.Ops(Stind_i, Ldc_i4_0, Ret);
        c.At(inspect);
        c.Ops(Ldarg_1, Ldind_i, Stloc_0, Ldloc_0);
        int present = c.Jump(Brtrue_s);
        c.Ops(Ldc_i4_0, Ret);
        c.At(present);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, Graph + "_source");
        c.Ops(Stloc_1);
        c.Address(1);
        c.Ops(Ldloc_0);
        c.Invoke(InSource);
        int external = c.Jump(Brfalse_s);
        c.Ops(Ldc_i4_1, Ret);
        c.At(external);
        c.Ops(Ldarg_0, Ldloc_0);
        c.Invoke(Graph + "Seen(IntPtr)Boolean");
        int seen = c.Jump(Brtrue_s);
        c.Ops(Ldarg_0, Ldloc_0, Ldloc_0);
        c.Invoke(CopyRemember);
        c.Enqueue(Ldloc_0);
        c.At(seen);
        c.Ops(Ldc_i4_0, Ret);
        c.End();

        c = new(this, m, Graph + "Fields(IntPtr,Boolean)Boolean");
        void Load(int slot) => c.Operand(Ldloc_s, slot);
        void Store(int slot) => c.Operand(Stloc_s, slot);
        void Visit()
        {
            c.Ops(Ldarg_2);
            c.Invoke(VisitReference);
            int next = c.Jump(Brfalse_s);
            c.Ops(Ldc_i4_1, Ret);
            c.At(next);
        }

        c.Ops(Ldarg_1, Ldind_i, Stloc_0, Ldloc_0);
        c.Core(TypeInfo + "get_HasPointers()Boolean");
        int references = c.Jump(Brtrue_s);
        c.Ops(Ldc_i4_0, Ret);
        c.At(references);
        c.Ops(Ldarg_1, Ldloc_0);
        c.Invoke(CopySize);
        c.Ops(Stloc_1, Ldloc_0);
        c.Core(TypeInfo + "get_GCSeriesCount()IntPtr");
        c.Ops(Stloc_2, Ldloc_2, Ldc_i4_0, Conv_i);
        int array = c.Jump(Ble_s);

        // Positive series describe contiguous reference fields, including
        // Exception._message. Visit every pointer up to the exclusive end.
        c.Ops(Ldc_i4_0);
        Store(5);
        int more = c.Jump(Br_s);
        int series = c.Pc;
        c.Ops(Ldarg_1, Ldloc_0);
        Load(5);
        c.Core(TypeInfo + "GCSeriesOffset(Int32)IntPtr");
        c.Ops(Add);
        Store(6);
        Load(6);
        c.Ops(Ldloc_0);
        Load(5);
        c.Core(TypeInfo + "GCSeriesSize(Int32)IntPtr");
        c.Ops(Conv_i8, Conv_i, Add, Ldloc_1, Conv_i8, Conv_i, Add);
        Store(7);
        int test = c.Jump(Br_s);
        int field = c.Pc;
        c.Ops(Ldarg_0);
        Load(6);
        Visit();
        Load(6);
        c.Word();
        c.Ops(Add);
        Store(6);
        c.At(test);
        Load(6);
        Load(7);
        c.Back(Blt_un_s, field);
        Load(5);
        c.Ops(Ldc_i4_1, Add);
        Store(5);
        c.At(more);
        Load(5);
        c.Ops(Ldloc_2, Conv_i4);
        c.Back(Blt_s, series);
        c.Ops(Ldc_i4_0, Ret);

        // Arrays of structs use repeated runs of pointers and byte skips.
        c.At(array);
        c.Ops(Ldarg_1, Ldloc_0, Ldc_i4_0);
        c.Core(TypeInfo + "GCSeriesOffset(Int32)IntPtr");
        c.Ops(Add, Stloc_3, Ldarg_1, Ldloc_1, Add);
        c.Word();
        c.Ops(Conv_i, Sub);
        Store(4);
        int remaining = c.Jump(Br_s);
        int pattern = c.Pc;
        c.Ops(Ldc_i4_0);
        Store(8);
        int another = c.Jump(Br_s);
        int pair = c.Pc;
        c.Ops(Ldloc_3, Ldloc_0);
        Load(8);
        c.Core(TypeInfo + "GCPatternPointers(Int32)UIntPtr");
        c.Index();
        Store(9);
        int inRun = c.Jump(Br_s);
        int element = c.Pc;
        c.Ops(Ldarg_0, Ldloc_3);
        Visit();
        c.Ops(Ldloc_3);
        c.Word();
        c.Ops(Add, Stloc_3);
        c.At(inRun);
        c.Ops(Ldloc_3);
        Load(9);
        c.Back(Blt_un_s, element);
        c.Ops(Ldloc_3, Ldloc_0);
        Load(8);
        c.Core(TypeInfo + "GCPatternSkip(Int32)UIntPtr");
        c.Ops(Conv_u8, Conv_u, Add, Stloc_3);
        Load(8);
        c.Ops(Ldc_i4_1, Add);
        Store(8);
        c.At(another);
        Load(8);
        c.Ops(Ldloc_2, Neg, Conv_i4);
        c.Back(Bge_s, remaining);
        c.Ops(Ldloc_3);
        Load(4);
        c.Back(Blt_un_s, pair);
        c.At(remaining);
        c.Ops(Ldloc_3);
        Load(4);
        c.Back(Blt_un_s, pattern);
        c.Ops(Ldc_i4_0, Ret);
        c.End();
    }
}
