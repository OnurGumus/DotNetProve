using System.Collections.Immutable;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

// A generated region shares the method's stack frame with its outlined
// callbacks. Keep the values path-local, including writes before a throw.
// This is a logical frame. No pointer arithmetic or physical layout is assumed.
// The same invocation owns every version of this frame, including its
// outlined callbacks. A separate helper has its own locals and resources.
sealed record ZeroFrame(Frame Owner, string Type, ImmutableDictionary<int, Val> Fields, ZeroResources? Resources = null);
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
            : ForwardsRecovery(target);
    }

    const string RunFrame = "System.Runtime.CatchFrames::Run(System.Runtime.CatchFrame*,fnptr,Void*)Void";

    // Recover is not a transparent wrapper. Run writes the exception to the
    // mark. Cleanup can promote it, so the failure path must reload that field.
    bool ForwardsRecovery(MethodRef method)
    {
        if (method.Key != "Catch::Recover(fnptr,Void*,Boolean,Boolean)System.Exception") return false;
        var m = method.M;
        int rva = m.R.GetMethodDefinition(method.H).RelativeVirtualAddress;
        if (rva == 0) return false;
        var body = m.Pe.GetMethodBody(rva);
        if (body.ExceptionRegions.Length != 0 ||
            Instructions(new Frame { Method = method, Il = body.GetILReader() }, false) is not { } code)
            return false;

        // Require Run(&mark, body, state), followed immediately by mark.Exception.
        int run = code.FindIndex(x => x.Code == Call &&
            world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)).Key == RunFrame);
        if (run < 4 || run + 8 >= code.Count ||
            code[run - 4] is not { Code: Ldloca_s, Operand: 0 } || code[run - 3].Code != Conv_u ||
            code[run - 2].Code != Ldarg_0 || code[run - 1].Code != Ldarg_1 ||
            world.Resolve(m, MetadataTokens.EntityHandle(code[run].Operand)) is not { HasThis: false, Def: { } fn } ||
            fn.M != world.Types.GetValueOrDefault("System.Object")?.M ||
            code[run + 1].Code != Ldloc_0 || code[run + 2].Code != Ldfld ||
            FieldName(m, code[run + 2].Operand) != "System.Runtime.CatchFrame::Exception" ||
            code[^3].Code != Ldloc_0 || code[^2].Code != Ldfld ||
            code[^2].Operand != code[run + 2].Operand || code[^1].Code != Ret)
            return false;

        int region = code.FindIndex(x => x.Code == Stfld &&
            FieldName(m, x.Operand) == "System.Runtime.CatchFrame::Region");
        if (region < 2 || region >= run - 4 || code[region - 2] is not { Code: Ldloca_s, Operand: 0 } ||
            code[region - 1].Code != Ldarg_2 || !Section(0, region - 2) || !Section(region + 1, run - 4))
            return false;

        // The SDK saves the result across lock cleanup. Without cleanup
        // Roslyn can branch directly on the field load.
        int test = run + 3;
        if (code[test].StoresLocal)
        {
            int error = code[test].Local;
            int store = test;
            while (++test < code.Count && !(code[test].Code is Brtrue_s or Brtrue &&
                code[test - 1].LoadsLocal && code[test - 1].Local == error)) { }
            if (error == 0 || test == code.Count || !Section(store + 1, test - 1, error)) return false;
        }
        if (code[test].Code is not (Brtrue_s or Brtrue)) return false;
        int failure = code.FindIndex(x => x.Pc == code[test].Target);
        return failure >= test + 3 && failure <= code.Count - 3 &&
            code[failure - 2].Code == Ldnull && code[failure - 1].Code == Ret &&
            Section(test + 1, failure - 2, handles: Ldc_i4_0) &&
            Section(failure, code.Count - 3, handles: Ldc_i4_1);

        // Setup and cleanup may branch internally, but may never bypass the
        // call, overwrite the saved result, or cross into another exit path.
        bool Section(int start, int end, int saved = -1, ILOpCode? handles = null)
        {
            for (int i = start; i < end; i++)
            {
                var x = code[i];
                if (x.LoadsLocal) continue;
                if (x.StoresLocal && x.Local != 0 && x.Local != saved) continue;
                switch (x.Code)
                {
                    // Once Run returns, only the SDK handle hook may take
                    // the mark's address. It can promote a temporary exception.
                    case Ldloca_s when x.Local == 0 && i > run:
                        if (i < start + 2 || i + 4 >= end || code[i - 2].Code != Ldsfld ||
                            FieldName(m, code[i - 2].Operand) != "Catch::s_handlesAfter" ||
                            !code[i - 1].StoresLocal || code[i + 1].Code != Conv_u || code[i + 2].Code != handles ||
                            !code[i + 3].LoadsLocal || code[i + 3].Local != code[i - 1].Local ||
                            code[i + 4].Code != Calli) return false;
                        i += 4;
                        break;
                    case Ldloca_s when x.Local != saved:
                    case Ldarg_3 or Ldc_i4_0 or Ldc_i4_1 or Ldnull or Conv_u or Ceq or Ldfld or Ldsfld:
                    case Initobj when i < run && i > start && code[i - 1] is { Code: Ldloca_s, Operand: > 0 }:
                    case Stsfld when i < run && FieldName(m, x.Operand) == "Catch/Tracker::s_instance":
                    case Calli when saved >= 0 && i > start && code[i - 1].LoadsLocal:
                        break;
                    case Stfld when i < region && FieldName(m, x.Operand) is
                        "System.Runtime.CatchFrame::Saved" or "System.Runtime.CatchFrame::Handles" or
                        "System.Runtime.CatchFrame::Inner":
                    case Stfld when i < run && FieldName(m, x.Operand) == "System.Runtime.CatchFrame::Locks":
                        break;
                    case Call or Callvirt when Short(world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)).Key) is
                        "System.Runtime.CatchFrames::get_InInterrupt" or "System.Runtime.ObjectAllocator::Get" or
                        "System.Runtime.ObjectAllocator::Set" or "System.Runtime.ObjectAllocator/HeapGuard::get_Enabled" or
                        "System.Runtime.ObjectAllocator/HeapGuard::get_Active" or "System.Runtime.ObjectAllocator/HeapGuard::set_Active" or
                        "ScratchForCatch::Before" or "ScratchForCatch::After":
                        break;
                    case Br_s or Brtrue_s or Brfalse_s or Beq_s or Bne_un_s
                        when x.Target > x.Pc && x.Target <= code[end].Pc && code.Exists(t => t.Pc == x.Target):
                        break;
                    default:
                        return false;
                }
            }
            return true;
        }
    }

    // Roslyn can allocate the display class at method entry but populate
    // its captures only after the handler. Each recovery path must get its
    // own first write. Never detach an initialized or exposed closure.
    static void SeparatePendingCaptures(State st, Frame owner)
    {
        if (st.Zero is not { } frame) return;
        var fields = frame.Fields;
        foreach (var (key, value) in frame.Fields)
        {
            if (value.Clo is not { Fields.Count: 0, Bound: null } closure || closure.UnusedIn != owner ||
                fields[key].Clo != closure) continue;
            var copy = value with { Clo = new(closure.Type, closure.Depth) { UnusedIn = owner } };
            foreach (var (token, alias) in fields)
                if (alias.Clo == closure) fields = fields.SetItem(token, copy);
            for (int i = 0; i < st.Locals.Length; i++)
                if (st.Locals[i].Clo == closure) st.Locals[i] = copy;
            for (int i = 0; i < st.Stack.Count; i++)
                if (st.Stack[i].Clo == closure) st.Stack[i] = copy;
        }
        if (fields != frame.Fields) st.Zero = frame with { Fields = fields };
    }

    // Only join frames with the same initialized fields. Preserve the identity
    // of references and caught exceptions, even when their printed values agree.
    readonly Dictionary<Val, int> _frameValues = new(ReferenceEqualityComparer.Instance);

    readonly Dictionary<ZeroResources, int> _resourceKeys = new(ReferenceEqualityComparer.Instance);

    string RegionKey(ZeroFrame frame)
    {
        var key = new System.Text.StringBuilder("|").Append(frame.Type);
        if (frame.Resources is { } resources)
        {
            if (!_resourceKeys.TryGetValue(resources, out int id))
                _resourceKeys.Add(resources, id = _resourceKeys.Count);
            key.Append("|resources").Append(id);
        }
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
        st.Zero = new(f, type, ImmutableDictionary<int, Val>.Empty);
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
        if (WorkerField(m, st, code, ref il)) return true;
        if (code is Call or Callvirt or Newobj)
        {
            var peek = il;
            var target = world.Resolve(m, MetadataTokens.EntityHandle(peek.ReadInt32()));
            if (code == Call && target.Key == SpawnOne && ZeroLibrary(target))
            {
                DrainWorker(target, f, st, peek, add);
                return true;
            }
            if (CleanupInstruction(target, f, st, code, ref peek))
            {
                st.Pc = peek.Offset;
                add(st);
                return true;
            }
        }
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
        if (m.TypeName(field.GetDeclaringType()) != frame.Type || (field.Attributes & FieldAttributes.Static) != 0)
            throw new Unsupported("aliased Zero exception frame field");
        string type = field.DecodeSignature(new TypeText(m), null);
        if (code == Ldflda)
        {
            if (type == "Boolean" && EnterNativeMonitor(m, f, st, token, ref il)) return true;
            throw new Unsupported("aliased Zero exception frame field");
        }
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
