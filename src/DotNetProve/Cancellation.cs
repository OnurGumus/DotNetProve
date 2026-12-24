using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    const string OperationCanceled = "System.OperationCanceledException";
    const string TaskCanceled = "System.Threading.Tasks.TaskCanceledException";
    const string TokenType = "System.Threading.CancellationToken";
    const string TokenCtor = TokenType + "::.ctor(Boolean)Void";

    // Zero defines its own exceptions in BflatLib, ZeroLib or the SDK source
    // compiled into the project. A local namesake cannot opt into the model.
    bool ZeroCancellationType(Module m, EntityHandle handle, string name)
    {
        if (name is not (OperationCanceled or TaskCanceled)) return false;
        if (handle.Kind == HandleKind.TypeDefinition) return ZeroCancellationType(m, null, name);
        if (handle.Kind != HandleKind.TypeReference) return false;
        var scope = m.R.GetTypeReference((TypeReferenceHandle)handle).ResolutionScope;
        return scope.Kind == HandleKind.AssemblyReference && ZeroCancellationType(m,
            m.R.GetString(m.R.GetAssemblyReference((AssemblyReferenceHandle)scope).Name), name);
    }

    bool ZeroCancellationType(Module m, string? assembly, string name, AssemblyNameInfo? identity = null)
    {
        if (assembly == null ? m != world.Specs || world.ZeroDotnetDirectory is not { Length: > 0 }
            : assembly is not ("ZeroLib" or "ZeroLib.Net" or "BflatLib")) return false;
        var owners = world.Modules.Where(x => assembly == null ? x == m :
            x.R.IsAssembly && x.R.StringComparer.Equals(x.R.GetAssemblyDefinition().Name, assembly)).ToArray();
        return owners is [var owner]
            && (identity == null || owner.R.GetAssemblyDefinition().GetAssemblyName().FullName == identity.FullName)
            && world.TaskDefinition(owner, name + "::.ctor()Void") is { } ctor
            && ZeroTaskRuntime(ctor);
    }

    static bool ReadsToken(Callee call) => call.Key is TokenType + "::get_IsCancellationRequested()Boolean"
        or TokenType + "::get_CanBeCanceled()Boolean" or TokenType + "::ThrowIfCancellationRequested()Void";

    bool ReadsToken(Module m, BlobReader il)
    {
        if (il.RemainingBytes < 5 || il.ReadByte() != (byte)ILOpCode.Call) return false;
        var call = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
        return ReadsToken(call) && CancellationMember(call);
    }

    bool CancellationMember(Callee call) => TaskRuntime(call)
        || call.ReferencedAssembly == "System.Threading" && DefinedBy(call, "System.Private.CoreLib");

    // Only tokens constructed from a Boolean or None have a fixed state.
    // A token backed by a mutable source cannot be treated as a snapshot.
    internal static readonly Val UnknownToken = new("unknown cancellation token", 0, null);
    static Val FixedToken(Cond canceled) => new("cancellation token", 0, null) { Cancellation = canceled };

    bool TokenCall(Callee call, State st, Frame f, int pc)
    {
        if (!call.Key.StartsWith(TokenType + "::", StringComparison.Ordinal) || !CancellationMember(call))
            return false;
        switch (call.Key)
        {
            case TokenType + "::get_None()" + TokenType:
                st.Stack.Add(FixedToken(Cond.False));
                return true;
            case TokenCtor:
                var value = FixedToken(_s.NonZero(TakeAsync(st)));
                if (TakeAsync(st).Held is not { IsArg: false } local || f.LocalSlots[local.Index].Kind != 'k')
                    throw new Unsupported("cancellation token constructor target");
                st.Locals[local.Index] = value;
                return true;
            case var _ when ReadsToken(call):
                var token = TakeAsync(st);
                if (token.Held is { } held)
                    token = (held.IsArg ? st.Args : st.Locals)[held.Index];
                if (token.Cancellation is not { } canceled) throw new Unsupported("unknown cancellation token state");
                if (call.Sig.ReturnType == "Void")
                {
                    ExceptionCheck(st, _s.Not(canceled), OperationCanceled, "throws " + OperationCanceled, f, pc);
                    st.Path = _s.And(st.Path, _s.Not(canceled));
                }
                else st.Stack.Add(_s.FromCond(canceled));
                return true;
            default:
                throw new Unsupported("cancellation token operation " + Short(call.Key));
        }
    }
}
