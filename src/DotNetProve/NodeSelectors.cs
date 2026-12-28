using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record NodeCapture(string Type, int Field) : NodeValue
    {
        public NodeValue? Value { get; set; }
    }
    sealed record NodeSelector(MethodRef Method) : NodeValue;
    sealed record FrozenNodes(NodeValue Source) : NodeValue;
    sealed record AdjacentExchange : ChainOrder;
    sealed record StableGroups(string Field, bool Greater, bool Negated) : NodeValue;
    const string ArraySnapshot = Linq + "ToArray(" + LinqSource + ")!!0[]`1";

    const string IndexedWhere = Linq + "Where(" + LinqSource + ",System.Func`3<!!0,Int32,Boolean>)" + LinqSource + "`1";
    bool IndexedFilter(Callee call, string node) =>
        call is { HasThis: false, Key: IndexedWhere, MethodArgs: [var item] } && item == node &&
        (call.ReferencedAssembly == "System.Linq" || ZeroEnumerable(call));

    sealed record ChainStride(int Step, int Offset) : ChainOrder;

    // Check the cache initializer and its only use together. An indexed
    // filter must consume the original snapshot and the actual index.
    MethodRef ReadNodePredicate(MethodRef spec, string node, List<Instruction> code, ref int pos, bool indexed, string consumerKey = LongCountPredicate)
    {
        var m = spec.M;
        Callee Target(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        // F# emits a fresh static delegate for a capture-free indexed predicate.
        if (indexed && m.IsFSharp && code.Skip(pos).Take(4).ToArray() is
            [{ Code: Ldnull }, { Code: Ldftn } fn, { Code: Newobj } create, { Code: ILOpCode.Call } call])
        {
            var ctorInfo = Target(create);
            RequireFrameworkMember(ctorInfo);
            if (ctorInfo.Key != "System.Func`3::.ctor(Object,IntPtr)Void" ||
                !ctorInfo.TypeArgs.SequenceEqual([node, "Int32", "Boolean"]) ||
                !IndexedFilter(Target(call), node) ||
                Target(fn) is not { HasThis: false, Def: { } method, MethodArgs: [],
                    Sig.ParameterTypes: [var first, "Int32"], Sig.ReturnType: "Boolean" } ||
                first != node || method.M != m) throw BadNodeSpec();
            var owner = m.R.GetMethodDefinition(method.H).GetDeclaringType();
            if (m.R.GetTypeDefinition(owner).GetMethods().Any(h =>
                m.R.GetString(m.R.GetMethodDefinition(h).Name) == ".cctor")) throw BadNodeSpec();
            pos += 4;
            return method;
        }
        var initializer = code.Skip(pos).Take(10).ToArray();
        if (initializer is not [{ Code: Ldsfld } cache, { Code: Dup }, { Code: Brtrue_s }, { Code: ILOpCode.Pop },
            { Code: Ldsfld }, { Code: Ldftn } function, { Code: Newobj } ctor, { Code: Dup },
            { Code: Stsfld }, { Code: ILOpCode.Call } consumer]) throw BadNodeSpec();
        var reader = m.Pe.GetMethodBody(m.R.GetMethodDefinition(spec.H).RelativeVirtualAddress).GetILReader();
        reader.Offset = cache.End;
        if (!CachedDelegate(spec, cache.Pc, cache.Operand, ref reader, out var predicate,
                indexed ? IndexedWhere : consumerKey) ||
            reader.Offset != consumer.Pc || predicate.Del is not { Target: not null, Fn: var lambda } ||
            lambda.M != m || Target(function) is not { HasThis: true, Def: var definition, MethodArgs: [],
                Sig.ParameterTypes: var parameters, Sig.ReturnType: "Boolean" } ||
            !parameters.SequenceEqual(indexed ? [node, "Int32"] : [node]) || definition != lambda) throw BadNodeSpec();
        var constructor = Target(ctor);
        RequireFrameworkMember(constructor);
        if (!constructor.TypeArgs.SequenceEqual(indexed ? [node, "Int32", "Boolean"] : [node, "Boolean"]))
            throw BadNodeSpec();
        if (indexed && !IndexedFilter(Target(consumer), node)) throw BadNodeSpec();
        pos += initializer.Length;
        return lambda;
    }

    ChainStride ReadStride(MethodRef predicate)
    {
        var attributes = predicate.M.R.GetMethodDefinition(predicate.H).Attributes;
        int index = attributes.HasFlag(MethodAttributes.Static) ? 1 : 2;
        if (NodeBody(predicate) is [{ Argument: var arg }, var divisor, { Code: Rem }, var residue, { Code: Ceq }, { Code: Ret }]
            && arg == index && IntLiteral(divisor) is int step && step > 0 && IntLiteral(residue) is int offset && offset >= 0 && offset < step)
            return new(step, offset);
        throw new Unsupported("expected a snapshot index modulo a positive constant compared with a residue");
    }

    // A single non-escaping closure, initialized once. The captured value
    // must be the same snapshot or input used by the returned comparison.
    NodeCapture ReadCapture(Module m, List<Instruction> code, int start, string node)
    {
        var alloc = world.Resolve(m, MetadataTokens.EntityHandle(code[0].Operand));
        if (alloc.Def is not { } ctor || ctor.M != m || !IsCtor(ctor) || !alloc.Sig.ParameterTypes.IsEmpty)
            throw BadNodeSpec();
        var owner = m.R.GetMethodDefinition(ctor.H).GetDeclaringType();
        var td = m.R.GetTypeDefinition(owner);
        if (td.GetFields().ToArray() is not [var field] || td.GetGenericParameters().Count != 0 ||
            td.BaseType.IsNil || m.TypeName(td.BaseType) != "System.Object" ||
            (td.Attributes & (TypeAttributes.ExplicitLayout | TypeAttributes.Abstract)) != 0 ||
            td.GetMethods().Any(h => m.R.GetString(m.R.GetMethodDefinition(h).Name) is ".cctor" or "Finalize"))
            throw BadNodeSpec();
        RequireEmptyConstructor(ctor);
        var fd = m.R.GetFieldDefinition(field);
        if (fd.Attributes.HasFlag(FieldAttributes.Static) ||
            fd.DecodeSignature(new TypeText(m), null) != (start == 2 ? node + "[]" : "Int32"))
            throw BadNodeSpec();
        var capture = new NodeCapture(m.TypeName(owner), MetadataTokens.GetToken(field));
        if (start == 5)
        {
            if (code[4].Operand != capture.Field) throw BadNodeSpec();
            capture.Value = new NodeInput(1);
        }
        return capture;
    }

    NodeSelector ReadSelector(Module m, string node, NodeCapture capture, Instruction fn, Instruction create)
    {
        if (create.Code != Newobj) throw BadNodeSpec();
        var target = world.Resolve(m, MetadataTokens.EntityHandle(fn.Operand));
        var ctor = world.Resolve(m, MetadataTokens.EntityHandle(create.Operand));
        RequireFrameworkMember(ctor);
        if (!target.HasThis || target.Def is not { } method || method.M != m ||
            DeclaringType(method) != capture.Type || target.MethodArgs.Length != 0) throw BadNodeSpec();
        bool indexed = capture.Value is FrozenNodes;
        if (ctor.Key != $"System.Func`{(indexed ? 3 : 2)}::.ctor(Object,IntPtr)Void" ||
            !ctor.TypeArgs.SequenceEqual(indexed ? [node, "Int32", node] : [node, "Boolean"]) ||
            !target.Sig.ParameterTypes.SequenceEqual(indexed ? [node, "Int32"] : [node]) ||
            target.Sig.ReturnType != (indexed ? node : "Boolean")) throw BadNodeSpec();
        return new(method);
    }

    NodeValue SelectNodes(Callee op, NodeValue source, MethodRef selector, NodeCapture capture, string node)
    {
        var body = NodeBody(selector);
        if (op.Key == Linq + "Select(" + LinqSource + ",System.Func`3<!!0,Int32,!!1>)System.Collections.Generic.IEnumerable`1<!!1>`2" &&
            op.MethodArgs.SequenceEqual([node, node]) && source is FrozenNodes { Source: ChainImage(0, 0, false) } &&
            ReferenceEquals(source, capture.Value))
        {
            // (i ^ 1) exchanges adjacent indices. An unmatched final
            // element maps to itself. Check both indices and the branch.
            if (body is [{ Argument: 2 }, { Code: Ldc_i4_1 }, { Code: Xor }, { Argument: 0 },
                    { Code: Ldfld } a, { Code: Ldlen }, { Code: Conv_i4 }, { Code: Blt or Blt_s } guard,
                    { Argument: 1 }, { Code: Ret }, { Argument: 0 } read, { Code: Ldfld } b,
                    { Argument: 2 }, { Code: Ldc_i4_1 }, { Code: Xor }, { Code: Ldelem_ref }, { Code: Ret }] &&
                guard.Target == read.Pc && a.Operand == capture.Field && b.Operand == capture.Field)
                return new AdjacentExchange();
            throw new Unsupported("unrecognized guarded index in a node projection");
        }
        if (op.Key == Linq + "OrderBy(" + LinqSource + ",System.Func`2<!!0,!!1>)System.Linq.IOrderedEnumerable`1<!!0>`2" &&
            op.MethodArgs.SequenceEqual([node, "Boolean"]) && source is ChainImage(0, 0, false) &&
            capture.Value is NodeInput(1) && body is [{ Argument: 1 }, { Code: Ldfld } key, { Argument: 0 },
                { Code: Ldfld } pivot, { Code: Clt or Cgt } comparison, .., { Code: Ret }] &&
            pivot.Operand == capture.Field && (body.Count == 6 || body is [_, _, _, _, _, { Code: Ldc_i4_0 }, { Code: Ceq }, _]) &&
            MetadataTokens.EntityHandle(key.Operand).Kind == HandleKind.FieldDefinition)
        {
            var m = selector.M;
            var field = m.R.GetFieldDefinition((FieldDefinitionHandle)MetadataTokens.EntityHandle(key.Operand));
            if (m.TypeName(field.GetDeclaringType()) == node)
                return new StableGroups(m.R.GetString(field.Name), comparison.Code == Cgt, body.Count == 8);
        }
        throw new Unsupported("unsupported node selector " + op.Key);
    }
}
