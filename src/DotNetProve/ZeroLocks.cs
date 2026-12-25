using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string ZeroLockType = "System.Threading.Lock";
    const string TakeLock = ZeroLockType + "::Enter()Void";
    const string LeaveLock = ZeroLockType + "::Exit()Void";
    const string HoldsLock = ZeroLockType + "::get_IsHeldByCurrentThread()Boolean";

    bool FreshLockCtor(Module m) => ZeroBody(m, ZeroLockType + "::.ctor()Void") is
        [{ Code: Ldarg_0 }, { Code: Call, Call: "System.Object::.ctor()Void" }, { Code: Ret }];

    bool LockWrapper(Callee call)
    {
        var code = ZeroWrapper(call);
        var m = call.RequireDefinition().M;
        if (call.HasThis)
        {
            if (!FreshLockCtor(m) || code is not [{ Code: Ldarg_0 }, { Code: Ldflda } state, ..] ||
                FieldName(m, state.Operand) != ZeroLockType + "::_state") return false;
            if (call.Key == HoldsLock)
                return code[2..] is [
                    { Code: Ldflda } owner, { Code: Call, Call: "System.Threading.Volatile::Read(IntPtr&)IntPtr" },
                    { Code: Call, Call: "LockOwner::get_Current()IntPtr" }, { Code: Ceq }, { Code: Ret }] &&
                    FieldName(m, owner.Operand) == "LockOwner::Owner";
            return code.Count > 2 && code[2] is { Code: Call, Call: "System.Runtime.CompilerServices.Unsafe::AsPointer(!!0&)Void*`1" } &&
                world.Resolve(m, MetadataTokens.EntityHandle(code[2].Operand)).MethodArgs is ["LockOwner"] &&
                (call.Key == TakeLock ? code[3..] is [{ Code: Ldc_i4_m1 },
                    { Code: Call, Call: "LockOwner::Enter(LockOwner*,Int32)Boolean" }, { Code: Pop }, { Code: Ret }]
                 : call.Key == LeaveLock && code[3..] is [{ Code: Ldstr },
                    { Code: Call, Call: "LockOwner::Exit(LockOwner*,String)Void" }, { Code: Ret }]);
        }
        return call.Key switch
        {
            EnterTaken => code is [
                { Code: Ldarg_1 }, { Code: Ldind_u1 }, { Code: Brfalse_s or Brfalse } test,
                { Code: Ldstr }, { Code: Ldstr }, { Code: Newobj, Call: "System.ArgumentException::.ctor(String,String)Void" },
                { Code: Throw }, { Code: Ldarg_0 } start, { Code: Ldc_i4_m1 },
                { Code: Call, Call: "MonitorTable::Enter(Object,Int32)Boolean" }, { Code: Pop },
                { Code: Ldarg_1 }, { Code: Ldc_i4_1 }, { Code: Stind_i1 }, { Code: Ret }] && test.Target == start.Pc,
            EnterLock => code is [{ Code: Ldarg_0 }, { Code: Ldc_i4_m1 },
                { Code: Call, Call: "MonitorTable::Enter(Object,Int32)Boolean" }, { Code: Pop }, { Code: Ret }],
            ExitLock => code is [{ Code: Ldarg_0 }, { Code: Call, Call: "MonitorTable::Exit(Object)Void" }, { Code: Ret }],
            IsEntered => code is [{ Code: Ldarg_0 }, { Code: Call, Call: "MonitorTable::IsEntered(Object)Boolean" }, { Code: Ret }],
            _ => false
        };
    }
}
