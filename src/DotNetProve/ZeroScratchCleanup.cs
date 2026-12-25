using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string ScratchKey = "Arena::s_scratchKey";
    const string ScratchBuffer = "ScratchThread::Buffer";
    const string ScratchDepth = "ScratchThread::Depth";
    const string ScratchArena = "ScratchThread::Arena";
    const string InPlaceScratch = "Arena::InPlace(Void*)ScratchThread*";
    const string SwapScratch = "Arena::SwapScratch(Void*)Void*";
    const string NewScratch = "Arena::NewScratchThread(Arena)ScratchThread*";
    const string SaveArena = "Arena::Save()Arena/Mark";
    const string RestoreArena = "Arena::Restore(Arena/Mark)Void";
    const string ScratchRules = "ScratchForCatch::s_instance";
    const string BeforeArgs = "(Void*&,Arena/Mark&,Int32&)Void*";
    const string AfterArgs = "(Void*,Void*,Arena/Mark,Int32)Void";

    sealed class ScratchCode(Proof proof, Module m, string method) : ZeroCode(proof, m, method, "scratch cleanup")
    {
        public void Install()
        {
            Field(Ldsfld, "ArenaScratchForCatch::Instance");
            Field(Stsfld, ScratchRules);
        }

        public int KeyReady()
        {
            Field(Ldsflda, "Arena::s_scratchKeyState");
            Core("System.Threading.Volatile::Read(Int32&)Int32");
            Ops(Ldc_i4_2);
            return Jump(Beq_s);
        }

        public void ReadKey()
        {
            Field(Ldsfld, ScratchKey);
            Core("System.Runtime.Platform::pthread_getspecific(UIntPtr)Void*");
        }

        public void WriteKey(ILOpCode value)
        {
            Field(Ldsfld, ScratchKey);
            Ops(value);
            Core("System.Runtime.Platform::pthread_setspecific(UIntPtr,Void*)Int32");
            int ok = Jump(Brfalse_s);
            Ops(Ldstr);
            Core("System.Environment::FailFast(String)Void");
            At(ok);
        }
    }

    bool _scratchCleanupChecked;
    void CheckScratchCleanup(Module m)
    {
        if (_scratchCleanupChecked) return;
        // The key is either null, an owned thread record, or a tagged
        // stack buffer. An owned thread can also have a buffer installed.
        var c = new ScratchCode(this, m, InPlaceScratch);
        c.Ops(Ldarg_0, Ldc_i4_1, Conv_i, And);
        int own = c.Jump(Brfalse_s);
        c.Ops(Ldarg_0, Ldc_i4_1, Conv_i, Sub, Ret);
        c.At(own);
        c.Ops(Ldarg_0, Stloc_0, Ldloc_0, Ldc_i4_0, Conv_u);
        int empty = c.Jump(Beq_s);
        c.Ops(Ldloc_0);
        c.Field(Ldfld, ScratchBuffer);
        c.Ops(Ldc_i4_0, Conv_u);
        int direct = c.Jump(Beq_s);
        c.Ops(Ldloc_0);
        c.Field(Ldfld, ScratchBuffer);
        c.Ops(Ret);
        c.At(empty);
        c.At(direct);
        c.Ops(Ldloc_0, Ret);
        c.End();

        c = new(this, m, "Arena::EnterScratch(Arena/Mark&)ScratchThread*");
        int ready = c.KeyReady();
        c.Invoke("Arena::CreateScratchKey()Void");
        c.At(ready);
        c.ReadKey();
        c.Invoke(InPlaceScratch);
        c.Ops(Stloc_0, Ldloc_0, Ldc_i4_0, Conv_u);
        int live = c.Jump(Bne_un_s);
        c.Invoke("Arena::CreateOwnScratch()ScratchThread*");
        c.Ops(Stloc_0);
        c.At(live);
        c.Ops(Ldarg_0, Ldloc_0);
        c.Field(Ldflda, ScratchArena);
        c.Invoke(SaveArena);
        c.Type(Stobj, "Arena/Mark");
        c.Ops(Ldloc_0);
        c.Field(Ldflda, ScratchDepth);
        c.Ops(Dup, Ldind_i4, Ldc_i4_1, Add, Stind_i4, Ldloc_0, Ret);
        c.End();

        c = new(this, m, "Arena::CreateOwnScratch()ScratchThread*");
        c.Invoke("Arena::get_ScratchBlockSize()UIntPtr");
        c.Ops(Ldstr, Ldc_i4_1);
        c.Field(Ldsfld, "Arena::ScratchMaxCapacity");
        c.Ops(Ldnull, Ldc_i4_0);
        c.Invoke("Arena::Create(UIntPtr,String,Boolean,UIntPtr,String,Int32)Arena");
        c.Ops(Dup);
        c.Invoke(NewScratch);
        c.Ops(Stloc_0);
        c.Invoke("Arena::KeptForGood(Arena)Void");
        c.Install();
        c.WriteKey(Ldloc_0);
        c.Ops(Ldloc_0, Ret);
        c.End();

        c = new(this, m, "Arena::LeaveScratch(ScratchThread*,Arena/Mark)Void");
        c.Ops(Ldarg_0);
        c.Field(Ldflda, ScratchDepth);
        c.Ops(Dup, Ldind_i4, Ldc_i4_1, Sub, Stind_i4, Ldarg_0);
        c.Field(Ldflda, ScratchArena);
        c.Ops(Ldarg_1);
        c.Invoke(RestoreArena);
        c.Ops(Ret);
        c.End();

        CheckScratchBuffer(m);
        CheckScratchSnapshot(m);
        CheckArenaRecovery(m);
        _scratchCleanupChecked = true;
    }

    void CheckScratchBuffer(Module m)
    {
        var c = new ScratchCode(this, m, SwapScratch);
        int ready = c.KeyReady();
        c.Ops(Ldarg_0, Ldc_i4_0, Conv_u);
        int create = c.Jump(Bne_un_s);
        c.Ops(Ldc_i4_0, Conv_u, Ret);
        c.At(create);
        c.Invoke("Arena::CreateScratchKey()Void");
        c.At(ready);
        c.ReadKey();
        c.Ops(Dup, Ldarg_0);
        int same = c.Jump(Beq_s);
        c.WriteKey(Ldarg_0);
        c.At(same);
        c.Ops(Ret);
        c.End();

        c = new(this, m, "Arena::EnterBuffer(System.Span`1<Byte>,Void*&)ScratchThread*");
        c.Install();
        c.Ops(Ldarg_0, Ldstr, Ldc_i4_1);
        c.Invoke("Arena::FromBuffer(System.Span`1<Byte>,String,Boolean)Arena");
        c.Invoke(NewScratch);
        c.Ops(Stloc_0, Ldloc_0, Ldc_i4_1);
        c.Field(Stfld, ScratchDepth);
        ready = c.KeyReady();
        c.Ops(Ldc_i4_0, Conv_u);
        int store = c.Jump(Br_s);
        c.At(ready);
        c.ReadKey();
        c.At(store);
        c.Ops(Stloc_1, Ldloc_1, Ldc_i4_0, Conv_u);
        int empty = c.Jump(Beq_s);
        c.Ops(Ldloc_1, Ldc_i4_1, Conv_i, And);
        int tagged = c.Jump(Brtrue_s);
        c.Ops(Ldarg_1, Ldloc_1);
        c.Field(Ldfld, ScratchBuffer);
        c.Ops(Stind_i, Ldloc_1, Ldloc_0);
        c.Field(Stfld, ScratchBuffer);
        int done = c.Jump(Br_s);
        c.At(empty);
        c.At(tagged);
        c.Ops(Ldarg_1, Ldloc_0, Ldc_i4_1, Conv_i, Add);
        c.Invoke(SwapScratch);
        c.Ops(Stind_i);
        c.At(done);
        c.Ops(Ldloc_0, Ret);
        c.End();

        c = new(this, m, "Arena::LeaveBuffer(ScratchThread*,Void*)Void");
        c.Ops(Ldarg_0, Ldc_i4_0);
        c.Field(Stfld, ScratchDepth);
        c.ReadKey();
        c.Ops(Stloc_0, Ldloc_0, Ldc_i4_1, Conv_i, And);
        tagged = c.Jump(Brtrue_s);
        c.Ops(Ldloc_0, Ldarg_1);
        c.Field(Stfld, ScratchBuffer);
        c.Ops(Ret);
        c.At(tagged);
        c.Ops(Ldarg_1);
        c.Invoke(SwapScratch);
        c.Ops(Pop, Ret);
        c.End();
    }

    void CheckScratchSnapshot(Module m)
    {
        var c = new ScratchCode(this, m, "ArenaScratchForCatch::Before" + BeforeArgs);
        c.Ops(Ldarg_1, Ldarg_2, Ldarg_3);
        c.Invoke("Arena::ScratchBeforeCatch" + BeforeArgs);
        c.Ops(Ret);
        c.End();
        c = new(this, m, "ArenaScratchForCatch::After" + AfterArgs);
        c.Ops(Ldarg_1, Ldarg_2, Ldarg_3);
        c.Operand(Ldarg_s, 4);
        c.Invoke("Arena::ScratchAfterCatch" + AfterArgs);
        c.Ops(Ret);
        c.End();

        c = new(this, m, "Arena::ScratchBeforeCatch" + BeforeArgs);
        c.Ops(Ldarg_0, Ldc_i4_0, Conv_u, Stind_i, Ldarg_1);
        c.Type(Initobj, "Arena/Mark");
        c.Ops(Ldarg_2, Ldc_i4_0, Stind_i4);
        int ready = c.KeyReady();
        c.Ops(Ldc_i4_0, Conv_u, Ret);
        c.At(ready);
        c.ReadKey();
        c.Ops(Stloc_0, Ldloc_0, Ldc_i4_0, Conv_u);
        int empty = c.Jump(Beq_s);
        c.Ops(Ldloc_0, Ldc_i4_1, Conv_i, And);
        int tagged = c.Jump(Brtrue_s);
        c.Ops(Ldarg_0, Ldloc_0);
        c.Field(Ldfld, ScratchBuffer);
        c.Ops(Stind_i);
        c.At(empty);
        c.At(tagged);
        c.Ops(Ldloc_0);
        c.Invoke(InPlaceScratch);
        c.Ops(Stloc_1, Ldloc_1, Ldc_i4_0, Conv_u);
        int none = c.Jump(Beq_s);
        c.Ops(Ldarg_1, Ldloc_1);
        c.Field(Ldflda, ScratchArena);
        c.Invoke(SaveArena);
        c.Type(Stobj, "Arena/Mark");
        c.Ops(Ldarg_2, Ldloc_1);
        c.Field(Ldfld, ScratchDepth);
        c.Ops(Stind_i4);
        c.At(none);
        c.Ops(Ldloc_0, Ret);
        c.End();

        // After a throw the abandoned stack buffer can already be dead.
        // Restore the entry key and buffer before looking up the live arena.
        c = new(this, m, "Arena::ScratchAfterCatch" + AfterArgs);
        ready = c.KeyReady();
        c.Ops(Ret);
        c.At(ready);
        c.ReadKey();
        c.Ops(Stloc_0, Ldloc_0, Ldarg_0);
        int same = c.Jump(Beq_s);
        c.Ops(Ldarg_0, Ldc_i4_0, Conv_u);
        int existing = c.Jump(Bne_un_s);
        c.Ops(Ldloc_0, Ldc_i4_1, Conv_i, And);
        tagged = c.Jump(Brtrue_s);
        c.Ops(Ldloc_0);
        c.Invoke("Arena::EmptyOwnScratch(ScratchThread*)Void");
        c.Ops(Ret);
        c.At(existing);
        c.At(tagged);
        c.WriteKey(Ldarg_0);
        c.At(same);
        c.Ops(Ldarg_0, Ldc_i4_0, Conv_u);
        empty = c.Jump(Beq_s);
        c.Ops(Ldarg_0, Ldc_i4_1, Conv_i, And);
        tagged = c.Jump(Brtrue_s);
        c.Ops(Ldarg_0, Ldarg_1);
        c.Field(Stfld, ScratchBuffer);
        c.At(empty);
        c.At(tagged);
        c.Ops(Ldarg_0);
        c.Invoke(InPlaceScratch);
        c.Ops(Stloc_1, Ldloc_1, Ldc_i4_0, Conv_u);
        none = c.Jump(Beq_s);
        c.Ops(Ldloc_1);
        c.Field(Ldfld, ScratchDepth);
        c.Ops(Ldarg_3);
        int unchanged = c.Jump(Ble_s);
        c.Ops(Ldloc_1);
        c.Field(Ldflda, ScratchArena);
        c.Ops(Ldarg_2);
        c.Invoke(RestoreArena);
        c.Ops(Ldloc_1, Ldarg_3);
        c.Field(Stfld, ScratchDepth);
        c.At(none);
        c.At(unchanged);
        c.Ops(Ret);
        c.End();

        // A thread with no entry key can have acquired its first owned
        // arena inside the failed callback. Reset and republish a new record.
        c = new(this, m, "Arena::EmptyOwnScratch(ScratchThread*)Void");
        c.Ops(Ldarg_0);
        c.Field(Ldfld, ScratchArena);
        c.Ops(Stloc_0, Ldc_i4_0, Conv_u);
        c.Invoke(SwapScratch);
        c.Ops(Pop);
        c.Operand(Ldloca_s, 0);
        c.Ops(Ldc_i4_1);
        c.Invoke("Arena::Reset(Boolean)Void");
        c.Ops(Ldloc_0);
        c.Invoke(NewScratch);
        c.Ops(Stloc_1);
        c.WriteKey(Ldloc_1);
        c.Ops(Ret);
        c.End();
    }
}
