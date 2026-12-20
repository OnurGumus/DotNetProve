using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    const string TemporaryBuilder = "Microsoft.FSharp.Control.TemporaryBuilder";
    const string ArenaResult = "Microsoft.FSharp.Control.ArenaResult`1";
    const string TemporaryValue = "Microsoft.FSharp.Control.TemporaryBuilders::get_temporary()" + TemporaryBuilder;
    const string TemporaryZero = TemporaryBuilder + "::Zero()" + ArenaResult + "<" + FSharpUnit + ">";
    const string TemporaryText = TemporaryBuilder + "::Return(String)" + ArenaResult + "<String>";
    const string TemporaryReturn = TemporaryBuilder + "::Return(!!0)" + ArenaResult + "<!!0>`1";
    const string TemporaryFinish = TemporaryBuilder + "::Finish(Temporary/Scope&," + ArenaResult + "<!!0>)!!0`1";
    const string TemporaryBody = FunctionType + "<" + FSharpUnit + "," + ArenaResult + "<!!0>>";
    const string TemporaryDelay = TemporaryBuilder + "::Delay(" + TemporaryBody + ")" + TemporaryBody + "`1";
    const string TemporaryRun = TemporaryBuilder + "::Run(" + TemporaryBody + ")!!0`1";

    static bool TemporaryScalar(string type) =>
        type is not ("IntPtr" or "UIntPtr") && PrimitiveRules.Scalar(type);

    bool BuilderMember(Module m, Instruction op)
    {
        var member = world.Resolve(m, MetadataTokens.EntityHandle(op.Operand));
        return m.IsFSharp && op.Code == ILOpCode.Call && ZeroLoanMember(member, "FSharp.Control")
            && member.HasThis == (op.Call is not (TemporaryValue or TemporaryFinish));
    }

    // fsc can send several Return sites to one Finish. Follow each arm
    // separately, skipping only stack-neutral steps that move forward
    // within the same temporary scope.
    static Instruction? FollowTemporaryReturn(Dictionary<int, Instruction> instructions, int pc, int end)
    {
        while (pc < end && instructions.TryGetValue(pc, out var step))
        {
            if (step.Code == ILOpCode.Nop) pc = step.End;
            else if (step.Code is ILOpCode.Br or ILOpCode.Br_s && step.Target > pc) pc = step.Target;
            else return step;
        }
        return null;
    }

    // With optimizations off fsc keeps Delay and Run. Follow only a freshly
    // constructed unit closure with a capture-only constructor. Captures
    // must be immutable values from outside this round. Analyze Invoke under
    // the row allocator, including all stores and direct helper calls.
    MethodRef? TemporaryCallback(Module m, Instruction create, Instruction delay, Instruction run)
    {
        if (delay.Call != TemporaryDelay || run.Call != TemporaryRun ||
            !BuilderMember(m, delay) || !BuilderMember(m, run)) return null;
        var ctor = world.Resolve(m, MetadataTokens.EntityHandle(create.Operand));
        var result = world.Resolve(m, MetadataTokens.EntityHandle(run.Operand));
        if (ctor.Def?.M != m || WorkerClosure(ctor) is not { } invoke ||
            result.MethodArgs is not [var type] ||
            !TemporaryScalar(type) && type is not ("String" or FSharpUnit) ||
            !result.MethodArgs.SequenceEqual(world.Resolve(m, MetadataTokens.EntityHandle(delay.Operand)).MethodArgs) ||
            world.Resolve(m, invoke.H).Sig.ReturnType != ArenaResult + "<" + type + ">" ||
            ctor.Sig.ParameterTypes.Any(t => !TemporaryScalar(t) && t is not ("String" or TemporaryBuilder)))
            return null;
        return invoke;
    }
}
