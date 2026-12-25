using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string Export = "System.Runtime.RuntimeExports::";
    const string TraceSize = "System.Runtime.ExceptionTrace::AllocationSize(Internal.Runtime.MethodTable*)UIntPtr";
    const string TraceEnabled = "System.Runtime.ExceptionTrace::get_Supported()Boolean";
    const string BaseBytes = TypeInfo + "get_BaseSize()UInt32";
    const string ElementBytes = TypeInfo + "get_ComponentSize()UInt32";
    const string AllocateObject = Export + "Allocate(Internal.Runtime.MethodTable*,UIntPtr)Object";
    const string AllocateBytes = Export + "AllocateZeroed(UIntPtr)IntPtr";
    const string ArrayBytes = Export + "ArraySize(Internal.Runtime.MethodTable*,Int32)UIntPtr";
    const string NewArrayCore = Export + "NewArray(Internal.Runtime.MethodTable*,Int32,Int32)Object";
    const string NoMemory = Export + "OutOfMemory()Void";

    sealed class AllocationCode(Proof proof, Module core, string method)
        : ZeroCode(proof, core, method, "copy allocation")
    {
        public void NativeSize() => Type(Sizeof, "System.UIntPtr");

        public void ReturnObject()
        {
            Ops(Ldloc_0, Ldarg_0, Stind_i);
            Operand(Ldloca_s, 0);
            Core(AsBits, "IntPtr", "Object");
            Ops(Ldind_ref, Ret);
            End();
        }
    }

    // Connect the sizes used by GraphCopy to the selected core library's
    // allocation paths. The host's word size and tracing flags are irrelevant.
    void CheckCopyAllocation()
    {
        var core = world.Types["System.Object"]?.M ?? throw new Unsupported("missing Zero core library");
        var c = new AllocationCode(this, core, BaseBytes);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, TypeInfo + "_baseSize");
        c.Ops(Ret);
        c.End();

        c = new(this, core, ElementBytes);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, TypeInfo + "_flags");
        c.Operand(Ldc_i4, int.MinValue);
        c.Ops(And);
        int variable = c.Jump(Brtrue_s);
        c.Ops(Ldc_i4_0, Ret);
        c.At(variable);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, TypeInfo + "_flags");
        c.Ops(Conv_u2, Ret);
        c.End();

        CheckCopyLayout(core);
        CheckArrayAllocation(core);
        CheckFixedAllocation(core);
        CheckObjectStorage(core);
        c = new(this, core, "System.IntPtr::get_MaxValue()IntPtr");
        c.Word();
        c.Ops(Ldc_i4_8);
        int wide = c.Jump(Beq_s);
        c.Operand(Ldc_i4, int.MaxValue);
        c.Ops(Conv_i, Ret);
        c.At(wide);
        c.Operand(Ldc_i8, long.MaxValue);
        c.Ops(Conv_i, Ret);
        c.End();
        CheckNativeStorage(core, resize: false);
        CheckNativeStorage(core, resize: true);
        CheckPromotionFailure(core);

        // NativeMemory.Copy takes source first. memmove takes destination first.
        c = new(this, core, NativeMemory + "Copy(Void*,Void*,UIntPtr)Void");
        c.Ops(Ldarg_1, Ldarg_0, Ldarg_2);
        c.Core("System.Runtime.Platform::memmove(Void*,Void*,UIntPtr)Void*");
        c.Ops(Pop, Ret);
        c.End();
    }

    // The inner Catch.Run must receive the reserved exception. Installation
    // and native dispatch are conditional, but verify which hook is installed
    // and follow its argument all the way to CatchFrames.Throw.
    void CheckPromotionFailure(Module core)
    {
        const string frames = "System.Runtime.CatchFrames::";
        const string hook = frames + "s_outOfMemory";
        const string callback = frames + "ThrowOutOfMemory()Void";
        const string reserve = frames + "s_outOfMemoryException";
        var c = new AllocationCode(this, core, Export + "ThrowOutOfMemoryIfCaught()Void");
        c.Field(Ldsfld, hook);
        c.Ops(Stloc_0, Ldloc_0, Ldc_i4_0, Conv_u);
        int missing = c.Jump(Beq_s);
        c.Ops(Ldloc_0);
        c.Indirect("Void");
        c.At(missing);
        c.Ops(Ret);
        c.End();

        const string of = TypeInfo + "Of()Internal.Runtime.MethodTable*`1";
        bool preallocated = CheckOomRegistration();

        c = new(this, core, callback);
        if (preallocated)
        {
            c.Field(Ldsflda, reserve);
            c.Core("System.Threading.Volatile::Read(IntPtr&)IntPtr");
            c.Ops(Stloc_0, Ldloc_0);
            int empty = c.Jump(Brfalse_s);
            c.Operand(Ldloca_s, 0);
            c.Core(AsBits, "IntPtr", "System.Exception");
            c.Ops(Ldind_ref);
            c.Core(frames + "Throw(Object)Void");
            c.At(empty);
        }
        else
        {
            c.Field(Ldsflda, "System.Runtime.CatchFrames/Oom::Slot");
            c.Core(of, "System.OutOfMemoryException");
            c.Ops(Ldstr);
            c.Core(frames + "Reserved(System.Runtime.CatchFrames/ExceptionSlot&,Internal.Runtime.MethodTable*,String)System.Exception");
            c.Core(frames + "Throw(Object)Void");
        }
        c.Ops(Ret);
        c.End();

        bool CheckOomRegistration()
        {
            var c = new AllocationCode(this, core, RunFrame);
            bool preallocated = c.NextIs(Ldsfld);
            int installed;
            if (preallocated)
            {
                c.Field(Ldsfld, frames + "s_throw");
                c.Ops(Ldc_i4_0, Conv_u);
                installed = c.Jump(Bne_un);
                CheckOomReserve(c);
                c.Field(Ldsfld, reserve);
                int unavailable = c.Jump(Brfalse_s);
                c.CoreCall(Ldftn, callback);
                c.Field(Stsfld, hook);
                c.At(unavailable);
            }
            else
            {
                c.Field(Ldsflda, frames + "s_throw");
                c.Ops(Stloc_1, Ldloc_1, Conv_u, Stloc_0, Ldloc_0);
                c.Core("System.Threading.Volatile::Read(IntPtr&)IntPtr");
                installed = c.Jump(Brtrue_s);
                c.CoreCall(Ldftn, callback);
                c.Field(Stsfld, hook);
            }
            c.CoreCall(Ldftn, frames + "Swap(Void*)Void*");
            c.Field(Stsfld, frames + "s_swap");
            c.CoreCall(Ldftn, frames + "Fail(Internal.Runtime.CompilerHelpers.RuntimeFailure,String)Void");
            c.Field(Stsfld, frames + "s_fail");
            if (preallocated)
            {
                if (c.NextIs(Call))
                    c.Core("System.Runtime.Faults::Catch()Void");
                c.CoreCall(Ldftn, frames + "Throw(Object)Void");
                c.Field(Stsfld, frames + "s_throw");
                c.At(installed);
            }
            else
            {
                c.Ops(Ldloc_0);
                c.CoreCall(Ldftn, frames + "Throw(Object)Void");
                c.Core("System.Threading.Volatile::Write(IntPtr&,IntPtr)Void");
                c.At(installed);
                c.Ops(Ldc_i4_0, Conv_u, Stloc_1);
            }
            c.Ops(Ldarg_0, Ldarg_1, Ldarg_2);
            c.Core(frames + "RunInner(System.Runtime.CatchFrame*,fnptr,Void*)Void");
            c.Ops(Ret);
            c.End();
            return preallocated;
        }

        static void CheckOomReserve(AllocationCode c)
        {
            c.Field(Ldsfld, reserve);
            int ready = c.Jump(Brtrue_s);
            c.Core(of, "System.OutOfMemoryException");
            c.Ops(Stloc_0, Ldc_i4_1, Conv_i);
            c.Core(TraceEnabled);
            int trace = c.Jump(Brtrue_s);
            c.Ops(Ldloc_0);
            c.Core(BaseBytes);
            c.Ops(Conv_u);
            int allocate = c.Jump(Br_s);
            c.At(trace);
            c.Ops(Ldloc_0);
            c.Core(TraceSize);
            c.At(allocate);
            c.Core("System.Runtime.Platform::calloc(UIntPtr,UIntPtr)Void*");
            c.Ops(Stloc_1, Ldloc_1);
            c.Back(Brfalse_s, ready);
            c.Ops(Ldloc_1, Ldloc_0, Stind_i);
            c.Operand(Ldloca_s, 1);
            c.Core(AsBits, "IntPtr", "System.Exception");
            c.Ops(Ldind_ref);
            c.Core("System.Exception::MessageOf(System.Exception)String&");
            c.Ops(Ldstr, Stind_ref);
            c.Field(Ldsflda, reserve);
            c.Ops(Ldloc_1, Ldc_i4_0, Conv_i);
            c.Core("System.Threading.Interlocked::CompareExchange(IntPtr&,IntPtr,IntPtr)IntPtr");
            c.Back(Brfalse_s, ready);
            c.Ops(Ldloc_1);
            c.Core("System.Runtime.Platform::free(Void*)Void");
            c.At(ready);
        }
    }

    void CheckArrayAllocation(Module core)
    {
        var c = new AllocationCode(this, core, Export + "RhpNewArray(Internal.Runtime.MethodTable*,Int32)Object");
        c.Ops(Ldarg_1, Ldc_i4_0);
        int valid = c.Jump(Bge_s);
        c.Core("Internal.Runtime.CompilerHelpers.ThrowHelpers::ThrowOverflowException()Void");
        c.At(valid);
        // The compact core calls ArraySize directly. Both variants have
        // the same checked size calculation and write the original length.
        if (world.ByKey(NewArrayCore)?.M == core)
        {
            c.Ops(Ldarg_0, Ldarg_1);
            c.Operand(Ldc_i4, 0x7fffffc7);
            c.Core(NewArrayCore);
            c.Ops(Ret);
            c.End();
            c = new(this, core, NewArrayCore);
            c.NativeSize();
            c.Ops(Ldc_i4_2);
            int small = c.Jump(Beq_s);
            c.Ops(Ldarg_1, Ldarg_2);
            int fits = c.Jump(Ble_un_s);
            c.Core(NoMemory);
            c.At(small);
            c.At(fits);
        }
        c.Ops(Ldarg_0, Ldarg_0, Ldarg_1);
        c.Core(ArrayBytes);
        c.Core(AllocateObject);
        c.Ops(Dup);
        const string raw = "System.Runtime.CompilerServices.RawData";
        c.Core("System.Runtime.CompilerServices.Unsafe::As(Object)!!0`1", raw);
        c.Field(Ldflda, raw + "::Data");
        c.Core(AsBits, "Byte", "Int32");
        c.Ops(Ldarg_1, Stind_i4, Ret);
        c.End();

        c = new(this, core, ArrayBytes);
        c.Ops(Ldarg_0);
        c.Core(ElementBytes);
        c.Ops(Stloc_0);
        c.NativeSize();
        c.Ops(Ldc_i4_8);
        int narrow = c.Jump(Bne_un_s);
        c.Ops(Ldarg_0);
        c.Core(BaseBytes);
        c.Ops(Conv_u, Ldarg_1, Conv_u, Ldloc_0, Conv_u, Mul, Add, Ret);
        c.At(narrow);
        c.NativeSize();
        c.Ops(Ldc_i4_4);
        int compact = c.Jump(Bne_un_s);
        // On 32-bit targets all three operands must widen before the
        // multiply-add. Narrow only after the 2 GiB rejection branch.
        c.Ops(Ldarg_0);
        c.Core(BaseBytes);
        c.Ops(Conv_u8, Ldarg_1, Conv_u8, Ldloc_0, Conv_u8, Mul, Add, Dup);
        c.Operand(Ldc_i4, int.MaxValue);
        c.Ops(Conv_i8);
        int accepted = c.Jump(Ble_un_s);
        c.Core(NoMemory);
        c.At(accepted);
        c.Ops(Conv_u, Ret);
        c.At(compact);
        c.Ops(Ldarg_1);
        c.Operand(Ldc_i4, ushort.MaxValue);
        int shortLength = c.Jump(Ble_un_s);
        c.Core(NoMemory);
        c.At(shortLength);
        c.Ops(Ldarg_0);
        c.Core(BaseBytes);
        c.Ops(Ldarg_1, Ldloc_0, Mul, Add, Dup);
        c.Operand(Ldc_i4, ushort.MaxValue);
        int shortSize = c.Jump(Ble_un_s);
        c.Core(NoMemory);
        c.At(shortSize);
        c.Ops(Conv_u, Ret);
        c.End();

        c = new(this, core, NoMemory);
        c.Core(Export + "ThrowOutOfMemoryIfCaught()Void");
        c.Ops(Ldstr);
        c.Core("System.Environment::FailFast(String)Void");
        c.Ops(Ret);
        c.End();
    }

    void CheckFixedAllocation(Module core)
    {
        if (ZeroPlatformConstant("get_Supported", "System.Runtime.ExceptionTrace") == null)
            throw new Unsupported("unrecognized Zero copy allocation trace setting");
        var c = new AllocationCode(this, core, TraceSize);
        c.Ops(Ldarg_0);
        c.Core(BaseBytes);
        c.Ops(Conv_u, Stloc_0);
        c.Core(TypeInfo + "Of()Internal.Runtime.MethodTable*`1", "System.Exception");
        c.Ops(Stloc_1, Ldloc_0, Ldloc_1);
        c.Core(BaseBytes);
        c.Ops(Conv_u);
        int candidate = c.Jump(Bge_un_s);
        c.Ops(Ldloc_0, Ret);
        c.At(candidate);
        c.Ops(Ldarg_0, Stloc_2);
        int test = c.Jump(Br_s);
        int visit = c.Pc;
        c.Ops(Ldloc_2, Ldloc_1);
        int parent = c.Jump(Bne_un_s);
        c.Ops(Ldloc_0);
        c.Operand(Ldc_i4_s, 33);
        c.NativeSize();
        c.Ops(Mul, Conv_i, Add, Ret);
        c.At(parent);
        c.Ops(Ldloc_2);
        c.Core(TypeInfo + "get_BaseType()Internal.Runtime.MethodTable*");
        c.Ops(Stloc_2);
        c.At(test);
        c.Ops(Ldloc_2, Ldc_i4_0, Conv_u);
        c.Back(Bne_un_s, visit);
        c.Ops(Ldloc_0, Ret);
        c.End();

        c = new(this, core, Export + "RhpNewFast(Internal.Runtime.MethodTable*)Object");
        c.Ops(Ldarg_0);
        c.Core(TraceEnabled);
        int traced = c.Jump(Brtrue_s);
        c.Ops(Ldarg_0);
        c.Core(BaseBytes);
        c.Ops(Conv_u);
        int allocate = c.Jump(Br_s);
        c.At(traced);
        c.Ops(Ldarg_0);
        c.Core(TraceSize);
        c.At(allocate);
        c.Core(AllocateObject);
        c.Ops(Ret);
        c.End();

        // A boxed value on a 32-bit target may need four bytes of
        // alignment padding. The addition itself is a UInt32 operation.
        c = new(this, core, Export + "RhpNewFastMisalign(Internal.Runtime.MethodTable*)Object");
        c.Ops(Ldarg_0);
        c.Core(BaseBytes);
        c.Ops(Ldc_i4_4, Add, Conv_u);
        c.Core(AllocateBytes);
        c.Ops(Stloc_0, Ldloc_0, Ldc_i4_7, Conv_i, And);
        int aligned = c.Jump(Brtrue_s);
        c.Ops(Ldloc_0, Ldc_i4_4, Conv_i, Add, Stloc_0);
        c.At(aligned);
        c.ReturnObject();
    }

    void CheckObjectStorage(Module core)
    {
        var c = new AllocationCode(this, core, AllocateObject);
        c.Ops(Ldarg_1);
        c.Core(AllocateBytes);
        c.Ops(Stloc_0);
        c.ReturnObject();

        const string allocator = "System.Runtime.ObjectAllocator::";
        c = new(this, core, AllocateBytes);
        c.Field(Ldsflda, allocator + "s_threadsWithSetting");
        c.Core("System.Threading.Volatile::Read(Int32&)Int32");
        int active = c.Jump(Brtrue_s);
        c.Ops(Ldc_i4_0, Conv_u);
        int select = c.Jump(Br_s);
        c.At(active);
        c.Core(allocator + "CurrentSetting()Void*");
        c.At(select);
        c.Ops(Stloc_1, Ldloc_1);
        c.Core(allocator + "HasAllocate(Void*)Boolean");
        int heap = c.Jump(Brfalse_s);
        c.Ops(Ldloc_1, Ldarg_0);
        c.Core(allocator + "Allocate(Void*,UIntPtr)Void*");
        c.Ops(Stloc_0);
        int check = c.Jump(Br_s);
        c.At(heap);
        c.Core("System.Runtime.ObjectAllocator/HeapGuard::Check()Void");
        c.Field(Ldsflda, Export + "s_allocatedBytes");
        c.Ops(Ldarg_0, Conv_u8);
        c.Core("System.Threading.Interlocked::Add(Int64&,Int64)Int64");
        c.Ops(Pop);
        c.Core("System.Runtime.AllocationReport::get_Enabled()Boolean");
        int reporting = c.Jump(Brtrue_s);
        c.Ops(Ldc_i4_1, Conv_i, Ldarg_0);
        c.Core("System.Runtime.Platform::calloc(UIntPtr,UIntPtr)Void*");
        int save = c.Jump(Br_s);
        c.At(reporting);
        c.Ops(Ldarg_0);
        c.Core("System.Runtime.AllocationReport::Allocate(UIntPtr)Void*");
        c.At(save);
        c.Ops(Stloc_0);
        c.At(check);
        c.Ops(Ldloc_0);
        int ok = c.Jump(Brtrue_s);
        c.Core(NoMemory);
        c.At(ok);
        c.Ops(Ldloc_0, Ret);
        c.End();
    }

    void CheckNativeStorage(Module core, bool resize)
    {
        const string allocate = NativeMemory + "Allocate(UIntPtr)Void*";
        const string reallocate = NativeMemory + "ReallocateBlock(Void*,UIntPtr)Void*";
        foreach (var name in resize ? new[] { "Realloc(Void*,UIntPtr)" } : new[] { "Alloc(UIntPtr)", "AllocZeroed(UIntPtr)" })
        {
            var wrapper = new AllocationCode(this, core, NativeMemory + name + "Void*");
            wrapper.Ops(Ldarg_0);
            if (resize) wrapper.Ops(Ldarg_1);
            wrapper.Core(resize ? reallocate : allocate);
            wrapper.Ops(Stloc_0);
            wrapper.Core("System.Runtime.LeakReport::get_Enabled()Boolean");
            int off = wrapper.Jump(Brfalse_s);
            if (resize) wrapper.Ops(Ldarg_0, Ldloc_0, Ldarg_1);
            else wrapper.Ops(Ldloc_0, Ldarg_0);
            wrapper.Ops(Ldc_i4_2);
            wrapper.Core(NativeMemory + (resize ? "Relisted(Void*,Void*,UIntPtr,Int32)Void" : "Listed(Void*,UIntPtr,Int32)Void"));
            wrapper.At(off);
            wrapper.Ops(Ldloc_0, Ret);
            wrapper.End();
        }
        var c = new AllocationCode(this, core, resize ? reallocate : allocate);
        var size = resize ? Ldarg_1 : Ldarg_0;
        c.Ops(size);
        c.Core("System.IntPtr::get_MaxValue()IntPtr");
        int tooLarge = c.Jump(Bgt_un_s);
        if (resize) c.Ops(Ldarg_0);
        c.Ops(size);
        int zero = c.Jump(Brfalse_s);
        c.Ops(size);
        int use = c.Jump(Br_s);
        c.At(zero);
        c.Ops(Ldc_i4_1, Conv_i);
        c.At(use);
        if (!resize) c.Ops(Ldc_i4_1, Conv_i);
        c.Core("System.Runtime.Platform::" + (resize ? "realloc(Void*,UIntPtr)Void*" : "calloc(UIntPtr,UIntPtr)Void*"));
        int check = c.Jump(Br_s);
        c.At(tooLarge);
        c.Ops(Ldc_i4_0, Conv_u);
        c.At(check);
        c.Ops(Dup, Ldc_i4_0, Conv_u);
        int ok = c.Jump(Bne_un_s);
        c.Core(Export + "ThrowOutOfMemoryIfCaught()Void");
        c.Ops(Ldstr);
        c.Core("System.Environment::FailFast(String)Void");
        c.At(ok);
        c.Ops(Ret);
        c.End();
    }
}
