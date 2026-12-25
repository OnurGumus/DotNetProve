using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string GraphSlot = Graph + "Slot(IntPtr)UIntPtr";
    const string GraphGrow = Graph + "Grow()Void";
    const string GraphSlots = CopyTables + "Slots";
    const string GraphMask = CopyTables + "Mask";
    const string FreeNative = NativeMemory + "Free(Void*)Void";

    sealed partial class GraphCode
    {
        // Growth inlines Slot with the new mask. Both computations must
        // agree on all bits of the multiplier, even on a 32-bit target.
        public void HashAddress()
        {
            Ops(Conv_i8, Ldc_i4_2, Shr_un);
            Operand(Ldc_i8, unchecked((long)0x9E3779B97F4A7C15UL));
            Ops(Mul);
            Operand(Ldc_i4_s, 32);
            Ops(Shr_un, Conv_u);
        }

        public void ReadTable(bool cacheMask)
        {
            Tables();
            Field(Ldfld, GraphSlots);
            Ops(Stloc_0);
            if (cacheMask)
            {
                Tables();
                Field(Ldfld, GraphMask);
                Ops(Stloc_1);
            }
            Ops(Ldarg_0, Ldarg_1);
            Invoke(GraphSlot);
            Ops(cacheMask ? Stloc_2 : Stloc_1);
        }

        // Keys occupy [0, capacity), values [capacity, 2 * capacity).
        // Even a matching key must be compared before following a link.
        public void Probe(bool returnCopy)
        {
            ReadTable(cacheMask: returnCopy);
            var slot = returnCopy ? Ldloc_2 : Ldloc_1;
            int test = Jump(Br_s);
            int probe = Pc;
            Ops(Ldloc_0, slot);
            Index();
            Ops(Ldind_i, Ldarg_1);
            int collision = Jump(Bne_un_s);
            if (returnCopy)
            {
                ValueSlot();
                Ops(Ldind_i, Ret);
            }
            else Ops(Ldc_i4_1, Ret);
            At(collision);
            Ops(slot, Ldc_i4_1, Conv_i, Add);
            if (returnCopy) Ops(Ldloc_1);
            else
            {
                Tables();
                Field(Ldfld, GraphMask);
            }
            Ops(And, returnCopy ? Stloc_2 : Stloc_1);
            At(test);
            Ops(Ldloc_0, slot);
            Index();
            Ops(Ldind_i);
            Back(Brtrue_s, probe);
        }

        public void ValueSlot()
        {
            Ops(Ldloc_0, Ldloc_1, Ldc_i4_1, Conv_i, Add, Ldloc_2, Add);
            Index();
        }

        // Remember and Grow insert only absent keys. Advance one position
        // modulo capacity until the first empty slot, just as in Probe.
        public void FindEmpty(bool growing)
        {
            void Slot()
            {
                if (growing) Operand(Ldloc_s, 5);
                else Ops(Ldloc_2);
            }
            int test = Jump(Br_s);
            int next = Pc;
            Slot();
            Ops(Ldc_i4_1, Conv_i, Add, growing ? Ldloc_2 : Ldloc_1, And);
            if (growing) Operand(Stloc_s, 5);
            else Ops(Stloc_2);
            At(test);
            Ops(growing ? Ldloc_3 : Ldloc_0);
            Slot();
            Index();
            Ops(Ldind_i);
            Back(Brtrue_s, next);
        }
    }

    void CheckGraphTables(Module m)
    {
        var c = new GraphCode(this, m, GraphSlot);
        c.Ops(Ldarg_1);
        c.HashAddress();
        c.Tables();
        c.Field(Ldfld, GraphMask);
        c.Ops(And, Ret);
        c.End();

        c = new(this, m, Graph + "Seen(IntPtr)Boolean");
        c.Probe(returnCopy: false);
        c.Ops(Ldc_i4_0, Ret);
        c.End();

        // A miss publishes the pair before any child is visited. The
        // post-increment count triggers growth at half capacity.
        c = new(this, m, CopyRemember);
        c.ReadTable(cacheMask: true);
        c.FindEmpty(growing: false);
        c.Ops(Ldloc_0, Ldloc_2);
        c.Index();
        c.Ops(Ldarg_1, Stind_i);
        c.ValueSlot();
        c.Ops(Ldarg_2, Stind_i);
        c.Tables();
        c.Field(Ldflda, CopyTables + "Count");
        c.Ops(Dup, Ldind_i, Ldc_i4_1, Add, Stloc_3, Ldloc_3, Stind_i, Ldloc_3, Ldc_i4_2, Conv_i, Mul, Ldloc_1);
        int enough = c.Jump(Ble_un_s);
        c.Ops(Ldarg_0);
        c.Invoke(GraphGrow);
        c.At(enough);
        c.Ops(Ret);
        c.End();

        CheckGraphGrowth(m);
        CheckGraphAppend(m);
        CheckGraphFinish(m);
    }

    void CheckGraphGrowth(Module m)
    {
        var c = new GraphCode(this, m, GraphGrow);
        // Locals 0 and 1 hold the old base and capacity. Locals 2 and 3
        // hold the new mask and base. Rehash every occupied old slot.
        void OldKey()
        {
            c.Ops(Ldloc_0);
            c.Operand(Ldloc_s, 4);
            c.Index();
            c.Ops(Ldind_i);
        }
        c.Tables();
        c.Field(Ldfld, GraphSlots);
        c.Ops(Stloc_0);
        c.Tables();
        c.Field(Ldfld, GraphMask);
        c.Ops(Ldc_i4_1, Conv_i, Add, Stloc_1, Ldloc_1, Ldc_i4_2, Conv_i, Mul, Ldc_i4_1, Conv_i, Sub, Stloc_2);
        c.Ops(Ldc_i4_2, Conv_i, Ldloc_2, Ldc_i4_1, Conv_i, Add, Mul);
        c.Word();
        c.Ops(Conv_i, Mul);
        c.Core(NativeMemory + "AllocZeroed(UIntPtr)Void*");
        c.Ops(Stloc_3, Ldc_i4_0, Conv_i);
        c.Operand(Stloc_s, 4);
        int test = c.Jump(Br);
        int visit = c.Pc;
        OldKey();
        int empty = c.Jump(Brfalse);
        OldKey();
        c.HashAddress();
        c.Ops(Ldloc_2, And);
        c.Operand(Stloc_s, 5);
        c.FindEmpty(growing: true);
        c.Ops(Ldloc_3);
        c.Operand(Ldloc_s, 5);
        c.Index();
        OldKey();
        c.Ops(Stind_i);
        c.Ops(Ldloc_3, Ldloc_2, Ldc_i4_1, Conv_i, Add);
        c.Operand(Ldloc_s, 5);
        c.Ops(Add);
        c.Index();
        c.Ops(Ldloc_0, Ldloc_1);
        c.Operand(Ldloc_s, 4);
        c.Ops(Add);
        c.Index();
        c.Ops(Ldind_i, Stind_i);
        c.At(empty);
        c.Operand(Ldloc_s, 4);
        c.Ops(Ldc_i4_1, Add);
        c.Operand(Stloc_s, 4);
        c.At(test);
        c.Operand(Ldloc_s, 4);
        c.Ops(Ldloc_1);
        c.Back(Blt_un, visit);
        c.Tables();
        c.Ops(Ldloc_3);
        c.Field(Stfld, GraphSlots);
        c.Tables();
        c.Ops(Ldloc_2);
        c.Field(Stfld, GraphMask);
        c.Ops(Ldloc_0);
        c.Core(FreeNative);
        c.Ops(Ret);
        c.End();
    }

    void CheckGraphAppend(Module m)
    {
        // Pending and Collections share this append. Reallocation must
        // publish the new base before storing at the pre-increment index.
        var c = new GraphCode(this, m, CopyAppend);
        c.Ops(Ldarg_1, Ldind_i, Ldarg_2, Ldind_i);
        int space = c.Jump(Bne_un_s);
        c.Ops(Ldarg_2, Ldarg_2, Ldind_i);
        int first = c.Jump(Brfalse_s);
        c.Ops(Ldarg_2, Ldind_i, Ldc_i4_2, Conv_i, Mul);
        int resize = c.Jump(Br_s);
        c.At(first);
        c.Operand(Ldc_i4_s, 16);
        c.Ops(Conv_i);
        c.At(resize);
        c.Ops(Stind_i, Ldarg_0, Ldarg_0, Ldind_i, Ldarg_2, Ldind_i);
        c.Word();
        c.Ops(Conv_i, Mul);
        c.Core(NativeMemory + "Realloc(Void*,UIntPtr)Void*");
        c.Ops(Stind_i);
        c.At(space);
        c.Ops(Ldarg_0, Ldind_i, Ldarg_1, Dup, Ldind_i, Stloc_0, Ldloc_0, Ldc_i4_1, Add, Stind_i, Ldloc_0);
        c.Index();
        c.Ops(Ldarg_3, Stind_i, Ret);
        c.End();
    }

    void CheckGraphFinish(Module m)
    {
        const string home = "System.Collections.Generic.IHasCollectionHome";
        var c = new GraphCode(this, m, Graph + "Finish()Void");
        c.Ops(Ldarg_0);
        c.Field(Ldflda, Graph + "_source");
        c.Field(Ldfld, "Arena::_state");
        c.Ops(Stloc_0, Ldc_i4_0, Conv_i, Stloc_1);
        int test = c.Jump(Br_s);
        int visit = c.Pc;
        c.Tables();
        c.Field(Ldfld, CopyTables + "Collections");
        c.Ops(Ldloc_1);
        c.Index();
        c.Ops(Ldind_i, Stloc_2);
        c.Address(2);
        c.Core(AsBits, "IntPtr", "Object");
        c.Ops(Ldind_ref);
        c.Type(Castclass, home);
        c.Ops(Ldloc_0);
        c.CoreCall(Callvirt, home + "::Copied(IntPtr)Void");
        c.Ops(Ldloc_1, Ldc_i4_1, Add, Stloc_1);
        c.At(test);
        c.Ops(Ldloc_1);
        c.Tables();
        c.Field(Ldfld, CopyTables + "CollectionCount");
        c.Back(Blt_un_s, visit);
        c.Ops(Ret);
        c.End();

        c = new(this, m, Graph + "Dispose()Void");
        c.Ops(Ldarg_0);
        c.Field(Ldfld, Graph + "_ticket");
        c.Invoke("Catch::Closing(Catch/Ticket)Boolean");
        int closed = c.Jump(Brfalse_s);
        c.Tables();
        c.Invoke(Graph + "Free(IntPtr)Void");
        c.At(closed);
        c.Ops(Ret);
        c.End();

        c = new(this, m, Graph + "Free(IntPtr)Void");
        c.Ops(Ldarg_0, Stloc_0);
        foreach (var table in new[] { "Slots", "Pending", "Collections" })
        {
            c.Ops(Ldloc_0);
            c.Field(Ldfld, CopyTables + table);
            c.Core(FreeNative);
        }
        c.Ops(Ldloc_0);
        c.Core(FreeNative);
        c.Ops(Ret);
        c.End();
    }
}
