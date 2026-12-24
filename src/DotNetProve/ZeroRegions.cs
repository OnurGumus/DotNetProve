using System.Collections.Immutable;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// A generated region shares the method's stack frame with its outlined
// callbacks. Keep the values path-local, including writes before a throw.
// This is a logical frame. No pointer arithmetic or physical layout is assumed.
sealed record ZeroFrame(string Type, ImmutableDictionary<int, Val> Fields);
sealed class ZeroCall(ZeroFrame initial)
{
    // Last instruction of this callback, even while a deeper callee runs.
    public ZeroFrame Current = initial;
}

sealed partial class Proof
{
    const string ProtectRegion = "Catch::ProtectRegion(fnptr,Void*,Boolean)System.Exception";
    const string ResumeRegion = "System.Runtime.CompilerServices.ExceptionRegion::Resume(System.Exception)System.Exception";
    static readonly Val FrameAddress = new Val("Zero frame", 0, null) { StackPointer = true };

    // These wrappers are transparent only if they forward the exact arguments
    // and return the result unmodified. A call anywhere in the body is insufficient.
    bool RegionForwarder(MethodRef method, bool resume)
    {
        var m = method.M;
        int rva = m.R.GetMethodDefinition(method.H).RelativeVirtualAddress;
        if (rva == 0) return false;
        var body = m.Pe.GetMethodBody(rva);
        if (body.ExceptionRegions.Length != 0) return false;
        var il = body.GetILReader();
        if (resume)
        {
            if (body.GetILBytes() is not [(byte)ILOpCode.Ldarg_0, (byte)ILOpCode.Call,
                _, _, _, _, (byte)ILOpCode.Ldarg_0, (byte)ILOpCode.Ret]) return false;
            il.Offset = 2;
        }
        else
        {
            if (body.GetILBytes() is not [(byte)ILOpCode.Ldarg_0, (byte)ILOpCode.Ldarg_1,
                (byte)ILOpCode.Ldc_i4_1, (byte)ILOpCode.Ldarg_2, (byte)ILOpCode.Call,
                _, _, _, _, (byte)ILOpCode.Ret]) return false;
            il.Offset = 5;
        }
        var call = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
        if (call.HasThis || call.Def is not { } target || target.M != m) return false;
        return resume ? target.Key == "System.Runtime.CatchFrames::Resume(System.Exception)Void"
            : target.Key == "Catch::Recover(fnptr,Void*,Boolean,Boolean)System.Exception"
                && CallsRuntime(target, "System.Runtime.CatchFrames::Run");
    }

    // Only join frames with the same initialized fields. Preserve the identity
    // of references and caught exceptions, even when their printed values agree.
    readonly Dictionary<Val, int> _frameValues = new(ReferenceEqualityComparer.Instance);

    string RegionKey(ZeroFrame frame)
    {
        var key = new System.Text.StringBuilder("|").Append(frame.Type);
        foreach (var (token, v) in frame.Fields.OrderBy(pair => pair.Key))
        {
            key.Append('|').Append(token).Append(':');
            if (v.Width > 0) key.Append(v.Width);
            else
            {
                if (!_frameValues.TryGetValue(v, out int id))
                    _frameValues.Add(v, id = _frameValues.Count);
                key.Append('r').Append(id);
            }
        }
        return key.ToString();
    }

    ZeroFrame MergeRegion(Cond c, ZeroFrame a, ZeroFrame b)
    {
        if (ReferenceEquals(a, b)) return b;
        var fields = b.Fields;
        foreach (var (token, value) in a.Fields)
            fields = fields.SetItem(token, MergeVal(c, value, fields[token]));
        return b with { Fields = fields };
    }

    bool RegionLocal(Frame f, State st, int index, Slot slot)
    {
        if (index != 0 || slot.Why is not { } type || !type.Contains("/<ExceptionState", StringComparison.Ordinal)
            || !UsesZeroCore()) return false;
        var m = f.Method.M;
        var owner = m.R.GetMethodDefinition(f.Method.H).GetDeclaringType();
        if (st.Zero?.Type == type) return true;
        if (world.Types.GetValueOrDefault(type) is not (var module, var handle) || module != m) return false;
        var td = m.R.GetTypeDefinition(handle);
        if (td.GetDeclaringType() != owner || m.TypeName(td.BaseType) != "System.ValueType"
            || !m.Has(td.GetCustomAttributes(), "System.Runtime.CompilerServices.IsByRefLikeAttribute")
            || (td.Attributes & TypeAttributes.LayoutMask) != TypeAttributes.SequentialLayout
            || !m.Pe.GetMethodBody(m.R.GetMethodDefinition(f.Method.H).RelativeVirtualAddress).LocalVariablesInitialized
            || st.Zero != null || _loopMethods.Contains(f.Method) || _concurrent != null)
            throw new Unsupported("an unrecognized Zero exception frame");
        st.Zero = new(type, ImmutableDictionary<int, Val>.Empty);
        f.CatchResults = true;
        return true;
    }

    static bool OutlinedCallback(Module m, MethodRef callback, MethodRef caller)
    {
        var method = m.R.GetMethodDefinition(callback.H);
        return method.GetDeclaringType() == m.R.GetMethodDefinition(caller.H).GetDeclaringType()
            && (method.Attributes & MethodAttributes.MemberAccessMask) == MethodAttributes.Private
            && m.R.GetString(method.Name).StartsWith("<Try", StringComparison.Ordinal);
    }

    // Consume the frame address only as the receiver of a field access or
    // as the state passed to ProtectRegion. A call has its own continuations.
    bool RegionInstruction(Module m, Frame f, State st, ILOpCode code, ref BlobReader il, Action<State> add)
    {
        var stack = st.Stack;
        var frame = st.Zero!;
        if (code == ILOpCode.Conv_u && stack.Count >= 2 && ReferenceEquals(stack[^1], FrameAddress)
            && stack[^2].Del != null)
            return true;
        if (code == ILOpCode.Call && stack.Count > 0 && stack[^1].CaughtType is { Length: > 0 } thrown)
        {
            var peek = il;
            var resume = world.Resolve(m, MetadataTokens.EntityHandle(peek.ReadInt32()));
            if (resume.Key != ResumeRegion || resume.Def is not { } def
                || def.M != world.Types.GetValueOrDefault("System.Object")?.M
                || resume.HasThis || !RegionForwarder(def, resume: true))
                return false;
            ExceptionCheck(st, Cond.False, thrown, "throws " + thrown, f, st.Pc, createsException: false);
            return true;
        }
        if (code == ILOpCode.Call && stack.Count >= 3 && ReferenceEquals(stack[^2], FrameAddress))
        {
            var call = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
            if (call.Key != ProtectRegion || !ZeroRun(call, region: true) || stack[^1].K is not (0 or 1)
                || stack[^3].Del is not { Target: null } callback || callback.Fn.M != m
                || !OutlinedCallback(m, callback.Fn, f.Method))
                throw new Unsupported("unrecognized Zero exception callback " + call.Key);
            RunCatch(call, [], f, st, st.Pc, il.Offset, add, region: new(frame));
            return true;
        }
        int count = code == ILOpCode.Stfld ? 2 : 1;
        if (code is not (ILOpCode.Ldfld or ILOpCode.Stfld or ILOpCode.Ldflda)
            || stack.Count < count || !ReferenceEquals(stack[^count], FrameAddress)) return false;
        int token = il.ReadInt32();
        if (MetadataTokens.EntityHandle(token) is not { Kind: HandleKind.FieldDefinition } h)
            throw new Unsupported("indirect Zero exception frame field");
        var field = m.R.GetFieldDefinition((FieldDefinitionHandle)h);
        if (m.TypeName(field.GetDeclaringType()) != frame.Type || (field.Attributes & FieldAttributes.Static) != 0
            || code == ILOpCode.Ldflda)
            throw new Unsupported("aliased Zero exception frame field");
        string type = field.DecodeSignature(new TypeText(m), null);
        if (code == ILOpCode.Stfld)
        {
            var value = stack[^1];
            if (value.StackPointer) throw new Unsupported("escaping Zero frame address");
            if (value.CaughtType == null) value = StoreTo(value, SlotOf(type));
            else if (type is not ("System.Exception" or "System.Object")
                && IsA(type, "System.Exception", cases: false) != true)
                throw new Unsupported("invalid Zero exception field");
            st.Zero = frame with { Fields = frame.Fields.SetItem(token, value) };
            stack.RemoveRange(stack.Count - 2, 2);
        }
        else
            stack[^1] = frame.Fields.TryGetValue(token, out var stored) ? stored : Zero(SlotOf(type));
        return true;
    }
}
