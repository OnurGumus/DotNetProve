using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string Promotion = "Catch/Promotion";
    const string PromotionSource = Promotion + "::Source";
    const string PromotionError = Promotion + "::Error";
    const string CopyDelegate = "Catch/Promote::Copy";
    const string CopyClosure = "Catch/Promote/<>c::";
    const string CopyCallback = CopyClosure + "<.cctor>b__1_0(Catch/Promotion&)Void";
    const string CopyOutRoot = "Arena::CopyOut(!!0)!!0`1";
    const string Graph = "Arena/GraphCopy::";
    const string TranslateRoot = Graph + "Translate(IntPtr)IntPtr";
    const string InSource = "Arena::IsLive(Void*)Boolean";
    const string AsBits = "System.Runtime.CompilerServices.Unsafe::As(!!0&)!!1&`2";

    class CopyCode(Proof proof, Module m, string method) : ZeroCode(proof, m, method, "exception promotion")
    {
        public void Address(int slot) => Operand(Ldloca_s, slot);
        public void FailFast()
        {
            Ops(Ldstr);
            Core("System.Environment::FailFast(String)Void");
        }
    }

    Module? _promotionChecked;
    void CheckPromotion(Module m, State st, Frame f)
    {
        if (_promotionChecked != m)
        {
            CheckCopyCallback(m);
            CheckCopyDispatch(m);
            CheckCopyOut(m);
            CheckGraphCopy(m);
            CheckCopyAllocation();
            _promotionChecked = m;
        }
        string allocation = world.ZeroPromotionOom
            ? "Promotion to a distinct live parent may succeed or fail during allocation or reallocation. On failure the recovery hook delivers a live reserved System.OutOfMemoryException. "
            : "A distinct live parent has enough space. Native allocation and reallocation succeed. ";
        NativeContract(f, st, "Zero exception promotion contract", allocation +
            "Native dispatch and cleanup work. Table sizes, layout, reference maps, headers and padding are valid. Successful allocations, zeroing, memmove and collection callbacks work. External references stay live.");
    }

    void CheckCopyCallback(Module m)
    {
        // The nested Run returns null on success and a replacement error
        // on failure. On success the copy must come from the updated local.
        var c = new CopyCode(this, m, "Catch::PromoteTemporary(Arena,System.Exception)System.Exception");
        c.Address(1);
        c.Type(Initobj, Promotion);
        c.Address(1);
        c.Ops(Ldarg_0);
        c.Field(Stfld, PromotionSource);
        c.Address(1);
        c.Ops(Ldarg_1);
        c.Field(Stfld, PromotionError);
        c.Ops(Ldloc_1, Stloc_0);
        c.Address(0);
        c.Field(Ldsfld, CopyDelegate);
        c.Invoke(CatchState, argument: Promotion);
        c.Ops(Dup);
        int failed = c.Jump(Brtrue_s);
        c.Ops(Pop, Ldloc_0);
        c.Field(Ldfld, PromotionError);
        c.At(failed);
        c.Ops(Ret);
        c.End();

        c = new(this, m, "Catch/Promote::.cctor()Void");
        c.Field(Ldsfld, CopyClosure + "<>9");
        c.Invoke(CopyCallback, Ldftn);
        c.Invoke("CatchAction`1::.ctor(Object,IntPtr)Void", Newobj, ownerArgument: Promotion);
        c.Field(Stsfld, CopyDelegate);
        c.Ops(Ret);
        c.End();

        c = new(this, m, CopyCallback);
        c.Ops(Ldarg_1, Ldarg_1);
        c.Field(Ldflda, PromotionSource);
        c.Ops(Ldarg_1);
        c.Field(Ldfld, PromotionError);
        c.Invoke(CopyOutRoot, argument: "System.Exception");
        c.Field(Stfld, PromotionError);
        c.Ops(Ret);
        c.End();
    }

    // Follow the ref state through the SDK's frame and trampoline. The
    // native Run call itself is shared with the already checked Recover.
    void CheckCopyDispatch(Module m)
    {
        const string pointer = "System.Runtime.CompilerServices.Unsafe::AsPointer(!!0&)Void*`1";
        const string asRef = "System.Runtime.CompilerServices.Unsafe::AsRef(Void*)!!0&`1";
        const string frame = "Catch/StateFrame`1<!!0>";
        const string instance = "Catch/StateInvoker`1";
        const string invoke = "Catch::Invoke(Catch/Invoker,Void*)System.Exception";
        const string trampoline = "Catch::Trampoline(Void*)Void";
        var c = new CopyCode(this, m, CatchState);
        c.Ops(Ldarg_1);
        int present = c.Jump(Brtrue_s);
        c.Ops(Ldstr, Newobj, Throw);
        c.At(present);
        c.Address(0);
        c.Ops(Ldarg_1);
        c.Field(Stfld, frame + "::Body");
        c.Address(0);
        c.Ops(Ldarg_0);
        c.Core(pointer, "!!0");
        c.Field(Stfld, frame + "::State");
        c.Field(Ldsfld, instance + "<!!0>::Instance");
        c.Address(0);
        c.Core(pointer, frame);
        c.Invoke(invoke);
        c.Ops(Ret);
        c.End();

        c = new(this, m, invoke);
        c.Address(0);
        c.Ops(Ldarg_0);
        c.Field(Stfld, "Catch/Call::Invoker");
        c.Address(0);
        c.Ops(Ldarg_1);
        c.Field(Stfld, "Catch/Call::Frame");
        c.Invoke(trampoline, Ldftn);
        c.Address(0);
        c.Ops(Conv_u, Ldc_i4_0, Ldc_i4_0);
        c.Invoke("Catch::Recover(fnptr,Void*,Boolean,Boolean)System.Exception");
        c.Ops(Ret);
        c.End();

        c = new(this, m, trampoline);
        c.Ops(Ldarg_0);
        c.Core(asRef, "Catch/Call");
        c.Ops(Stloc_0, Ldloc_0);
        c.Field(Ldfld, "Catch/Call::Invoker");
        c.Ops(Ldloc_0);
        c.Field(Ldfld, "Catch/Call::Frame");
        c.Invoke("Catch/Invoker::Invoke(Void*)Void", Callvirt);
        c.Ops(Ret);
        c.End();

        c = new(this, m, instance + "::.cctor()Void");
        c.Invoke(instance + "::.ctor()Void", Newobj, ownerArgument: "!0");
        c.Field(Stsfld, instance + "<!0>::Instance");
        c.Ops(Ret);
        c.End();

        const string state = "Catch/StateFrame`1<!0>";
        c = new(this, m, instance + "::Invoke(Void*)Void");
        c.Ops(Ldarg_1);
        c.Core(asRef, state);
        c.Ops(Stloc_0, Ldloc_0);
        c.Field(Ldfld, state + "::Body");
        c.Ops(Ldloc_0);
        c.Field(Ldfld, state + "::State");
        c.Core(asRef, "!0");
        c.Invoke("CatchAction`1::Invoke(!0&)Void", Callvirt, ownerArgument: "!0");
        c.Ops(Ret);
        c.End();
    }

    void CheckCopyOut(Module m)
    {
        var c = new CopyCode(this, m, CopyOutRoot);
        c.Ops(Ldarg_1);
        c.Type(Box, "!!0");
        int present = c.Jump(Brtrue_s);
        c.Address(0);
        c.Type(Initobj, "!!0");
        c.Ops(Ldloc_0, Ret);
        c.At(present);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, "Arena::_state");
        c.Ops(Ldc_i4_0, Conv_u);
        int created = c.Jump(Bne_un_s);
        c.FailFast();
        c.At(created);
        c.Invoke("Arena::CurrentAllocator()Arena/AllocatorSetting");
        c.Field(Ldfld, "Arena/AllocatorSetting::Context");
        c.Ops(Ldarg_0);
        c.Field(Ldfld, "Arena::_state");
        int distinct = c.Jump(Bne_un_s);
        c.FailFast();
        c.At(distinct);
        c.Address(1);
        c.Ops(Ldarg_0);
        c.Type(Ldobj, "Arena");
        c.Invoke(Graph + ".ctor(Arena)Void");
        c.Operand(Ldarga_s, 1);
        c.Core(AsBits, "!!0", "IntPtr");
        c.Ops(Ldind_i, Stloc_2, Ldarg_0, Ldloc_2);
        c.Invoke(InSource);
        int owned = c.Jump(Brtrue_s);
        c.Address(1);
        c.Ops(Ldloc_2);
        c.Invoke(Graph + "OutsideReachesSource(IntPtr)Boolean");
        int external = c.Jump(Brfalse_s);
        c.Address(1);
        c.Invoke(Graph + "Dispose()Void");
        c.FailFast();
        c.At(owned);
        c.At(external);
        c.Address(1);
        c.Ops(Ldloc_2);
        c.Invoke(TranslateRoot);
        c.Ops(Stloc_3);
        foreach (var method in new[] { "Run", "Finish", "Dispose" })
        {
            c.Address(1);
            c.Invoke(Graph + method + "()Void");
        }
        c.Address(3);
        c.Core(AsBits, "IntPtr", "!!0");
        c.Type(Ldobj, "!!0");
        c.Ops(Ret);
        c.End();
    }
}
