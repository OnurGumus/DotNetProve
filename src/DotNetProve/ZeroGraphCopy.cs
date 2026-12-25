using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string CopyTables = "Arena/Tables::";
    const string NativeMemory = "System.Runtime.InteropServices.NativeMemory::";
    const string TypeInfo = "Internal.Runtime.MethodTable::";
    const string CopySize = Graph + "SizeOf(IntPtr,Internal.Runtime.MethodTable*)UIntPtr";
    const string DuplicateObject = Graph + "CopyObject(IntPtr)IntPtr";
    const string CopyAppend = Graph + "Append(IntPtr**,UIntPtr*,UIntPtr*,IntPtr)Void";
    const string CopyRemember = Graph + "Remember(IntPtr,IntPtr)Void";
    const string VisitReference = Graph + "Field(IntPtr*,Boolean)Boolean";

    sealed partial class GraphCode(Proof proof, Module m, string method) : CopyCode(proof, m, method)
    {
        public void Tables()
        {
            Ops(Ldarg_0);
            Field(Ldfld, Graph + "_t");
        }

        public void Index()
        {
            Ops(Conv_u8);
            Word();
            Ops(Conv_i8, Mul, Conv_u, Add);
        }

        public void Enqueue(ILOpCode value, bool collection = false)
        {
            void Pointer(string field)
            {
                Tables();
                Field(Ldflda, CopyTables + field);
                Ops(Conv_u);
            }
            Pointer(collection ? "Collections" : "Pending");
            Pointer(collection ? "CollectionCount" : "PendingCount");
            Pointer(collection ? "CollectionCapacity" : "PendingCapacity");
            Ops(value);
            Invoke(CopyAppend);
        }

        public void ReadLength()
        {
            Ops(Ldarg_0);
            Word();
            Ops(Conv_i, Add, Ldind_i4);
        }
    }

    void CheckGraphCopy(Module m)
    {
        // The map starts empty. Pending holds copies with outgoing references.
        var c = new GraphCode(this, m, Graph + ".ctor(Arena)Void");
        c.Ops(Ldarg_0, Ldarg_1);
        c.Field(Stfld, Graph + "_source");
        c.Ops(Ldarg_0);
        c.Type(Sizeof, "Arena/Tables");
        c.Ops(Conv_i);
        c.Core(NativeMemory + "AllocZeroed(UIntPtr)Void*");
        c.Field(Stfld, Graph + "_t");
        c.Ops(Ldarg_0);
        c.Tables();
        c.Invoke(Graph + "Free(IntPtr)Void", Ldftn);
        c.Ops(Ldc_i4_0, Conv_u);
        c.Address(0);
        c.Type(Initobj, "Catch/Reservation");
        c.Ops(Ldloc_0);
        c.Invoke("Catch::Opened(IntPtr,fnptr,fnptr,Catch/Reservation)Catch/Ticket");
        c.Field(Stfld, Graph + "_ticket");
        c.Tables();
        c.Operand(Ldc_i4_s, 63);
        c.Ops(Conv_i);
        c.Field(Stfld, CopyTables + "Mask");
        c.Tables();
        c.Ops(Ldc_i4_2, Conv_i);
        c.Tables();
        c.Field(Ldfld, CopyTables + "Mask");
        c.Ops(Ldc_i4_1, Conv_i, Add, Mul);
        c.Word();
        c.Ops(Conv_i, Mul);
        c.Core(NativeMemory + "AllocZeroed(UIntPtr)Void*");
        c.Field(Stfld, CopyTables + "Slots");
        c.Tables();
        c.Operand(Ldc_i4_s, 64);
        c.Ops(Conv_i);
        c.Field(Stfld, CopyTables + "PendingCapacity");
        c.Tables();
        c.Tables();
        c.Field(Ldfld, CopyTables + "PendingCapacity");
        c.Word();
        c.Ops(Conv_i, Mul);
        c.Core(NativeMemory + "Alloc(UIntPtr)Void*");
        c.Field(Stfld, CopyTables + "Pending");
        c.Ops(Ret);
        c.End();

        CheckGraphTables(m);
        CheckTranslation(m);
        CheckObjectCopy(m);
        CheckCopyQueue(m, translate: false);
        CheckCopyQueue(m, translate: true);
        CheckCopyFields(m);
    }

    void CheckTranslation(Module m)
    {
        // Null and outside references are shared. A hit returns the
        // corresponding copy from the second half of the slot table.
        var c = new GraphCode(this, m, TranslateRoot);
        c.Ops(Ldarg_1);
        int nil = c.Jump(Brfalse_s);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, Graph + "_source");
        c.Operand(Stloc_s, 4);
        c.Address(4);
        c.Ops(Ldarg_1);
        c.Invoke(InSource);
        int owned = c.Jump(Brtrue_s);
        c.At(nil);
        c.Ops(Ldarg_1, Ret);
        c.At(owned);
        c.Probe(returnCopy: true);

        // Publish the mapping before processing any child references.
        c.Ops(Ldarg_1);
        c.Invoke(DuplicateObject);
        c.Ops(Stloc_3, Ldarg_0, Ldarg_1, Ldloc_3);
        c.Invoke(CopyRemember);
        c.Ops(Ldloc_3, Ldind_i);
        c.Core(TypeInfo + "get_HasPointers()Boolean");
        int leaf = c.Jump(Brfalse_s);
        c.Enqueue(Ldloc_3);
        c.At(leaf);
        c.Address(3);
        c.Core(AsBits, "IntPtr", "Object");
        c.Ops(Ldind_ref);
        c.Type(Isinst, "System.Collections.Generic.IHasCollectionHome");
        int ordinary = c.Jump(Brfalse_s);
        c.Enqueue(Ldloc_3, collection: true);
        c.At(ordinary);
        c.Ops(Ldloc_3, Ret);
        c.End();
    }

    void CheckObjectCopy(Module m)
    {
        // SizeOf counts both header slots and a variable payload for strings
        // and arrays. CopyObject preserves the new allocation's method table.
        var c = new GraphCode(this, m, CopySize);
        c.Ops(Ldarg_1);
        c.Core(BaseBytes);
        c.Ops(Conv_u, Stloc_0, Ldarg_1);
        c.Core(ElementBytes);
        c.Ops(Stloc_1, Ldloc_1);
        int fixedSize = c.Jump(Brfalse_s);
        c.Ops(Ldloc_0);
        c.ReadLength();
        c.Ops(Conv_u, Ldloc_1, Conv_u, Mul, Add, Stloc_0);
        c.At(fixedSize);
        c.Ops(Ldloc_0, Ret);
        c.End();

        c = new(this, m, DuplicateObject);
        c.Ops(Ldarg_0, Ldind_i, Stloc_0, Ldloc_0);
        c.Core(ElementBytes);
        int array = c.Jump(Brtrue_s);
        c.Word();
        c.Ops(Ldc_i4_4);
        int wide = c.Jump(Bne_un_s);
        c.Ops(Ldloc_0);
        c.Core(TypeInfo + "get_RequiresAlign8()Boolean");
        int regular = c.Jump(Brfalse_s);
        c.Ops(Ldloc_0);
        c.Core(TypeInfo + "get_IsValueType()Boolean");
        int boxed = c.Jump(Brtrue_s);
        c.At(wide);
        c.At(regular);
        c.Ops(Ldloc_0);
        c.Core(Export + "RhpNewFast(Internal.Runtime.MethodTable*)Object");
        int made = c.Jump(Br_s);
        c.At(boxed);
        c.Ops(Ldloc_0);
        c.Core(Export + "RhpNewFastMisalign(Internal.Runtime.MethodTable*)Object");
        c.Back(Br_s, made);
        c.At(array);
        c.Ops(Ldloc_0);
        c.ReadLength();
        c.Core(Export + "RhpNewArray(Internal.Runtime.MethodTable*,Int32)Object");
        c.At(made);
        c.Ops(Stloc_1);
        c.Address(1);
        c.Core(AsBits, "Object", "IntPtr");
        c.Ops(Ldind_i, Stloc_2, Ldloc_0);
        c.Core(ElementBytes);
        int variable = c.Jump(Brtrue_s);
        c.Core(TraceEnabled);
        int traced = c.Jump(Brtrue_s);
        c.At(variable);
        c.Ops(Ldloc_0);
        c.Core(BaseBytes);
        c.Ops(Conv_u);
        int compare = c.Jump(Br_s);
        c.At(traced);
        c.Ops(Ldloc_0);
        c.Core(TraceSize);
        c.At(compare);
        c.Ops(Stloc_3, Ldloc_3, Ldloc_0);
        c.Core(BaseBytes);
        c.Ops(Conv_u);
        int extended = c.Jump(Bne_un_s);
        c.Ops(Ldarg_0, Ldloc_0);
        c.Invoke(CopySize);
        c.Ops(Ldc_i4_2, Conv_i);
        c.Word();
        c.Ops(Conv_i, Mul, Sub);
        int length = c.Jump(Br_s);
        c.At(extended);
        c.Ops(Ldloc_3);
        c.Word();
        c.Ops(Conv_i, Sub);
        c.At(length);
        c.Operand(Stloc_s, 4);
        c.Ops(Ldarg_0);
        c.Word();
        c.Ops(Conv_i, Add, Ldloc_2);
        c.Word();
        c.Ops(Conv_i, Add);
        c.Operand(Ldloc_s, 4);
        c.Core(NativeMemory + "Copy(Void*,Void*,UIntPtr)Void");
        c.Ops(Ldloc_2, Ret);
        c.End();
    }
}
