using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // The abstract values in a spec are separate from the symbolic heap
    // used to prove its implementation. Only a snapshot can cross the
    // transformation and still describe the original contents.
    abstract record NodeValue;
    sealed record NodeInput(int Index) : NodeValue;
    sealed record NodeNumber(int Value) : NodeValue;
    sealed record NodeName(string Name) : NodeValue;
    sealed record NodeNames(string[] Names) : NodeValue;
    sealed record PredicateInput : NodeValue;
    sealed record NodeReceiver : NodeValue;
    sealed record NodeResult : NodeValue;
    sealed record TreeSnapshot : NodeValue;
    sealed record KeySnapshot(bool After) : NodeValue;
    sealed record OrderCheck(string Key) : NodeValue;
    sealed record NodeCheck(string Marker, NodeValue[] Args) : NodeValue;
    sealed record NodeEquality(NodeValue Left, NodeValue Right) : NodeValue;
    sealed record NodeNegation(NodeValue Operand) : NodeValue;

    enum NodeDomain { Chain, SharedChains, DisjointChains, Tree, TreeKeys, Forest }
    sealed record KeyLookup(int Field) : NodeValue;
    enum KeyOperation { None, Contains, Add, Remove, Preserve, Lookup }
    sealed record NodeFormula(Callee Target, MethodRef? Constructor, NodeValue Claim, string? OrderedBy,
        KeyOperation Keys);

    // result == null ? !present : present && result.key == requested
    // C# places the non-null case first. F# places it after the null case.
    static KeyLookup ReadKeyLookup(List<Instruction> tail, Dictionary<int, NodeValue> locals)
    {
        if (tail.Count != 16 || !tail[0].StoresLocal || !tail[1].LoadsLocal ||
            tail[0].Local != tail[1].Local) throw BadNodeSpec();
        int result = tail[0].Local;
        bool nullFirst = tail[2].Code is Brtrue or Brtrue_s;
        if (!nullFirst && tail[2].Code is not (Brfalse or Brfalse_s)) throw BadNodeSpec();
        int miss = nullFirst ? 3 : 12, hit = nullFirst ? 7 : 3;
        bool Present(Instruction x) => x.LoadsLocal && x.Local != result &&
            locals.GetValueOrDefault(x.Local) is PredicateInput;
        if (tail[2].Target != tail[nullFirst ? hit : miss].Pc ||
            !Present(tail[miss]) || tail[miss + 1].Code != Ldc_i4_0 ||
            tail[miss + 2].Code != Ceq || tail[miss + 3].Code != Ret ||
            !Present(tail[hit]) || tail[hit + 1].Code is not (Brfalse or Brfalse_s) ||
            tail[hit + 1].Target != tail[hit + 7].Pc ||
            !tail[hit + 2].LoadsLocal || tail[hit + 2].Local != result ||
            tail[hit + 3].Code != Ldfld || tail[hit + 4].Argument != 1 ||
            tail[hit + 5].Code != Ceq || tail[hit + 6].Code != Ret ||
            tail[hit + 7].Code != Ldc_i4_0 || tail[hit + 8].Code != Ret) throw BadNodeSpec();
        return new(tail[hit + 3].Operand);
    }

    static Unsupported BadNodeSpec() =>
        new("expected a node snapshot, one transformation and a comparison in a standalone spec");

    static string[] NodeFieldNames(Module m, int count, Instruction array, Func<Instruction> take)
    {
        if (count is < 1 or > MaxTreeLinks || array.Code != Newarr ||
            m.TypeName(MetadataTokens.EntityHandle(array.Operand)) != "System.String") throw BadNodeSpec();
        var names = new string[count];
        for (int i = 0; i < count; i++)
        {
            if (take().Code != Dup || IntLiteral(take()) != i || take() is not { Code: Ldstr } name ||
                take().Code != Stelem_ref) throw BadNodeSpec();
            names[i] = m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(name.Operand)));
        }
        return names;
    }

    // Interpret the straight-line part after the input assumptions. Every
    // instruction runs in source order, even when its result is overwritten.
    // The only supported branch is the false exit of an ordered-set check.
    NodeFormula ReadNodeFormula(MethodRef spec, List<Instruction> code, int pos, string node, int arity,
        NodeDomain domain, string? inputKey, PredicateInput? initial, NodeCapture? capture)
    {
        var m = spec.M;
        bool chain = domain is NodeDomain.Chain or NodeDomain.SharedChains or NodeDomain.DisjointChains;
        bool keyed = domain == NodeDomain.TreeKeys;
        bool shared = domain == NodeDomain.SharedChains;
        var stack = new Stack<NodeValue>();
        var locals = new Dictionary<int, NodeValue>();
        if (capture != null) locals[0] = capture;
        if (initial != null) stack.Push(initial);
        NodeValue Pop() => stack.TryPop(out var value) ? value : throw BadNodeSpec();
        Instruction Take() => pos < code.Count ? code[pos++] : throw BadNodeSpec();
        string Name(Instruction x) => m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(x.Operand)));
        Callee? transform = null;
        MethodRef? ctor = null;
        OrderCheck? order = null;
        int? falseExit = null;
        KeySnapshot? edited = null;
        var keys = KeyOperation.None;

        NodeValue Marker(string key, NodeValue[] args)
        {
            bool after = transform != null;
            if (after && key is NodesMarker or TreeNodesMarker or ForestNodesMarker)
                throw new Unsupported("take node snapshots before the transformation");
            return (key, args) switch
            {
                (NodesMarker, [NodeInput(var i)]) when chain && i < arity => shared
                    ? new Runs([i == 0 ? RunId.Left : RunId.Right, RunId.Shared])
                    : new ChainImage(i),
                (TreeNodesMarker, [NodeInput(0)]) when domain == NodeDomain.Tree => new TreeSnapshot(),
                (ForestNodesMarker, [NodeInput(0), NodeInput(2)]) when domain == NodeDomain.Forest => new TreeSnapshot(),
                (TreeKeysMarker, [NodeInput(0), NodeName(var k)]) when keyed && !after && k == inputKey =>
                    new KeySnapshot(false),
                (TreeKeysMarker, [NodeResult, NodeName(var k)]) when keyed && after && k == inputKey =>
                    new KeySnapshot(true),
                (SortedMarker, [NodeResult, NodeName(var k)]) when chain && after => new OrderCheck(k),
                (InOrderMarker, [NodeResult, NodeName(var k)]) when keyed && after => new OrderCheck(k),
                (SameNodesMarker or SameNodeSetMarker or MirrorMarker or SameTreeMarker or PermutationMarker or OrderMarker or
                    ChildInsertedMarker or ChildReplacedMarker or ChildRemovedMarker or RecursiveRemovalMarker or
                    ChildMovedMarker, _) when after => new NodeCheck(key, args),
                _ => throw BadNodeSpec()
            };
        }

        void Invoke(Instruction x)
        {
            var op = world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
            if (x.Code == Newobj)
            {
                if (ctor != null || transform != null || op.Sig.ParameterTypes.Length != 0) throw BadNodeSpec();
                ctor = op.RequireDefinition();
                if (!IsCtor(ctor)) throw BadNodeSpec();
                stack.Push(new NodeReceiver());
                return;
            }
            if (!op.HasThis && x.Code != ILOpCode.Call) throw BadNodeSpec();
            var args = new NodeValue[op.Sig.ParameterTypes.Length + (op.HasThis ? 1 : 0)];
            for (int i = args.Length - 1; i >= 0; i--) args[i] = Pop();

            // F# emits a call for reference identity where C# emits ceq.
            // Restrict this to a node result and a node snapshot lookup.
            if (chain && !op.HasThis && op.Key == "System.Object::ReferenceEquals(Object,Object)Boolean" &&
                args is [NodeResult, ChainLookup] or [ChainLookup, NodeResult])
            {
                RequireFrameworkMember(op);
                stack.Push(new NodeEquality(args[0], args[1]));
                return;
            }
            if (capture != null && !op.HasThis && op.ReferencedAssembly == "System.Linq")
            {
                if (op.Key == ArraySnapshot && op.MethodArgs is [var item] && item == node &&
                    args is [ChainImage or StableGroups] && transform == null)
                    stack.Push(new FrozenNodes(args[0]));
                else if (args is [var source, NodeSelector(var fn)] && (source is FrozenNodes || transform == null))
                    stack.Push(SelectNodes(op, source, fn, capture, node));
                else throw BadNodeSpec();
                return;
            }
            if (!op.HasThis && op.MethodArgs is [var type] && type == node)
            {
                // Zero ships Enumerable in zerocore. Only accept projections
                // resolved to the selected runtime, never a local lookalike.
                bool zeroLinq = op.ReferencedAssembly == "System.Private.CoreLib" &&
                    op.Def != null && UsesZeroCore() && op.Def.M == world.Types["System.Object"]?.M;
                stack.Push(op.ReferencedAssembly == "System.Linq" || zeroLinq
                    ? ProjectNodes(op.Key, args, domain, x.Pc) : Marker(op.Key, args));
                return;
            }
            const string comparer = "System.Collections.Generic.ReferenceEqualityComparer";
            if (shared && op.Key == comparer + "::get_Instance()" + comparer && args.Length == 0)
            {
                RequireFrameworkMember(op);
                stack.Push(new IdentityComparer());
                return;
            }
            if (keyed && op is { HasThis: true, TypeArgs: ["Int32"], MethodArgs: [] })
            {
                RequireFrameworkMember(op);
                if (transform == null && keys == KeyOperation.None &&
                    args is [KeySnapshot(false) before, NodeInput(1)])
                {
                    keys = op.Key switch
                    {
                        HashSetType + "::Contains(!0)Boolean" => KeyOperation.Contains,
                        HashSetType + "::Add(!0)Boolean" => KeyOperation.Add,
                        HashSetType + "::Remove(!0)Boolean" => KeyOperation.Remove,
                        _ => throw BadNodeSpec()
                    };
                    if (keys == KeyOperation.Contains) stack.Push(new PredicateInput());
                    else
                    {
                        var discard = Take();
                        if (discard.Code != ILOpCode.Pop && !(m.IsFSharp && discard.StoresLocal &&
                            !code.Any(x => x.LoadsLocal && x.Local == discard.Local))) throw BadNodeSpec();
                        edited = before;
                    }
                    return;
                }
                // Equal snapshots are distinct mutable sets. Compare the
                // particular instance edited by Add or Remove.
                if (op.Key != HashSetType + "::SetEquals(System.Collections.Generic.IEnumerable`1<!0>)Boolean" ||
                    args is not [KeySnapshot(false) expected, KeySnapshot(true)])
                    throw BadNodeSpec();
                if (arity == 1 && keys == KeyOperation.None) keys = KeyOperation.Preserve;
                else if (!ReferenceEquals(expected, edited)) throw BadNodeSpec();
                stack.Push(new NodeCheck(TreeKeysMarker, args));
                return;
            }
            // Only the one actual transformation can have effects. Its
            // definition, receiver and signature are checked by TryNodeSpec.
            if (transform != null || args.Length != arity + (op.HasThis ? 1 : 0) ||
                op.HasThis && args[0] is not NodeReceiver) throw BadNodeSpec();
            for (int i = 0; i < arity; i++)
                if (args[i + (op.HasThis ? 1 : 0)] is not NodeInput(var index) || index != i) throw BadNodeSpec();
            transform = op;
            if (op.Sig.ReturnType != "Void") stack.Push(new NodeResult());
        }

        while (pos < code.Count)
        {
            if (keyed && keys == KeyOperation.Contains && transform?.Sig.ReturnType == node &&
                stack.Count == 1 && stack.Peek() is NodeResult && order == null)
            {
                // Read the whole postcondition, including both arms and all branch
                // targets. The input set must have been captured before the call.
                var lookup = ReadKeyLookup(code.GetRange(pos, code.Count - pos), locals);
                return new(transform, ctor, lookup, null, KeyOperation.Lookup);
            }
            var x = Take();
            if (x.Argument >= 0) stack.Push(new NodeInput(x.Argument));
            else if (x.StoresLocal) locals[x.Local] = Pop();
            else if (x.LoadsLocal) stack.Push(locals.GetValueOrDefault(x.Local) ?? throw BadNodeSpec());
            else if (IntLiteral(x) is int n) stack.Push(new NodeNumber(n));
            else switch (x.Code)
            {
                case Stfld when capture != null && x.Operand == capture.Field && capture.Value == null:
                    if (Pop() is not FrozenNodes snapshot || !ReferenceEquals(Pop(), capture)) throw BadNodeSpec();
                    capture.Value = snapshot;
                    break;
                case Ldfld when capture != null && x.Operand == capture.Field && ReferenceEquals(Pop(), capture):
                    stack.Push(capture.Value ?? throw BadNodeSpec());
                    break;
                case Ldftn when capture != null && ReferenceEquals(Pop(), capture):
                    stack.Push(ReadSelector(m, node, capture, x, Take()));
                    break;
                case Ldnull when m.IsFSharp && domain == NodeDomain.Chain:
                case Ldsfld when domain == NodeDomain.Chain:
                    if (Pop() is not ChainImage(0, 0, false)) throw BadNodeSpec();
                    pos--; // Read the entire initializer, including the target load.
                    stack.Push(ReadStride(ReadNodePredicate(spec, node, code, ref pos, indexed: true)));
                    break;
                case Ldstr: stack.Push(new NodeName(Name(x))); break;
                case Newarr:
                    if (Pop() is not NodeNumber(var count)) throw BadNodeSpec();
                    stack.Push(new NodeNames(NodeFieldNames(m, count, x, Take)));
                    break;
                case Dup when stack.Count > 0: stack.Push(stack.Peek()); break;
                case Newobj or ILOpCode.Call or Callvirt: Invoke(x); break;
                case Sub or Sub_ovf or Div when domain == NodeDomain.Chain:
                    if (Pop() is not NodeNumber(var literal) || Pop() is not ChainIndex { Divisor: 1 } index)
                        throw BadNodeSpec();
                    stack.Push(x.Code switch
                    {
                        Div when literal > 0 => index with { Divisor = literal },
                        Sub or Sub_ovf when literal >= 0 && index.Subtract == 0 => index with { Subtract = literal },
                        _ => throw new Unsupported("snapshot indices require a nonnegative offset and a positive divisor")
                    });
                    break;
                case Ceq:
                    var right = Pop();
                    var left = Pop();
                    stack.Push(right is NodeNumber(0) ? new NodeNegation(left) : new NodeEquality(left, right));
                    break;
                case Brfalse or Brfalse_s when order == null && stack.Count == 1:
                    order = Pop() as OrderCheck ?? throw BadNodeSpec();
                    falseExit = x.Target;
                    break;
                case Ret when transform != null && stack.Count == 1:
                    if (falseExit != null && (Take() is not { Code: Ldc_i4_0 } zero ||
                        zero.Pc != falseExit || Take().Code != Ret)) throw BadNodeSpec();
                    if (pos != code.Count) throw BadNodeSpec();
                    return new(transform, ctor, Pop(), order?.Key, keys);
                default: throw BadNodeSpec();
            }
        }
        throw BadNodeSpec();
    }
}
