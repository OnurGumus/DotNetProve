using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    const string QueueType = "System.Collections.Generic.Queue`1";
    const string StackType = "System.Collections.Generic.Stack`1";
    const string QueueEnumerator = QueueType + "/Enumerator";
    const string StackEnumerator = StackType + "/Enumerator";
    const string GetQueueEnumerator = QueueType + "::GetEnumerator()" + QueueEnumerator + "<!0>";
    const string GetStackEnumerator = StackType + "::GetEnumerator()" + StackEnumerator + "<!0>";
    const string QueueNext = QueueEnumerator + "::MoveNext()Boolean";
    const string QueueCurrent = QueueEnumerator + "::get_Current()!0";
    const string QueueDispose = QueueEnumerator + "::Dispose()Void";
    const string StackNext = StackEnumerator + "::MoveNext()Boolean";
    const string StackCurrent = StackEnumerator + "::get_Current()!0";
    const string StackDispose = StackEnumerator + "::Dispose()Void";
    const string TryDequeue = QueueType + "::TryDequeue(!0&)Boolean";
    const string TryPop = StackType + "::TryPop(!0&)Boolean";
    const string QueueTryPeek = QueueType + "::TryPeek(!0&)Boolean";
    const string StackTryPeek = StackType + "::TryPeek(!0&)Boolean";

    static bool QueueOrStack(string type) => type.EndsWith('>') &&
        (type.StartsWith(QueueType + "<", StringComparison.Ordinal) ||
         type.StartsWith(StackType + "<", StringComparison.Ordinal));

    static bool QueueStackSite(string? key) => key != null &&
        (key.StartsWith(QueueType + "::", StringComparison.Ordinal) ||
         key.StartsWith(StackType + "::", StringComparison.Ordinal));

    enum QueueStackEffect { Construct, Count, Peek, Insert, Remove, Clear, Resize, Copy, Contains, Enumerate }
    readonly record struct QueueStackOperation(QueueStackEffect Effect, int Arity, bool ReportsResult,
        bool Scalar, bool Text, string Name);

    QueueStackOperation QueueStackOwnershipOperation(Module m, Instruction op)
    {
        var callee = world.Resolve(m, MetadataTokens.EntityHandle(op.Operand));
        RequireFrameworkMember(callee);
        if (!callee.HasThis || callee.MethodArgs.Length != 0 || callee.TypeArgs is not [var element])
            throw new Unsupported("unrecognized queue or stack call");
        CheckElementName(element);
        bool scalar = PrimitiveRules.Scalar(element);
        if (!scalar && !BoxPreservesReference(element))
            throw new Unsupported("unsupported queue or stack element " + element);
        bool queue = callee.Key.StartsWith(QueueType + "::", StringComparison.Ordinal);
        string member = callee.Key[((queue ? QueueType : StackType).Length + 2)..];
        var effect = member switch
        {
            ".ctor()Void" or ".ctor(Int32)Void" when op.Code == ILOpCode.Newobj => QueueStackEffect.Construct,
            "get_Count()Int32" or "get_Capacity()Int32" => QueueStackEffect.Count,
            "Enqueue(!0)Void" when queue => QueueStackEffect.Insert,
            "Push(!0)Void" when !queue => QueueStackEffect.Insert,
            "Peek()!0" or "TryPeek(!0&)Boolean" => QueueStackEffect.Peek,
            "Dequeue()!0" or "TryDequeue(!0&)Boolean" when queue => QueueStackEffect.Remove,
            "Pop()!0" or "TryPop(!0&)Boolean" when !queue => QueueStackEffect.Remove,
            "Clear()Void" => QueueStackEffect.Clear,
            "EnsureCapacity(Int32)Int32" or "TrimExcess()Void" or "TrimExcess(Int32)Void" => QueueStackEffect.Resize,
            "ToArray()!0[]" when scalar => QueueStackEffect.Copy,
            "Contains(!0)Boolean" when SetElement(element) => QueueStackEffect.Contains,
            _ when callee.Key is GetQueueEnumerator or GetStackEnumerator => QueueStackEffect.Enumerate,
            _ => throw new Unsupported("unmodelled queue or stack operation " + Short(callee.Key))
        };
        return new(effect, callee.Sig.ParameterTypes.Length, callee.Sig.ReturnType != "Void",
            scalar, element == "String", queue ? "queue" : "stack");
    }
}
