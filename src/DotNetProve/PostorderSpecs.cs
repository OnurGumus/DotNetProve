using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string PostContains = Linq + "Contains(" + LinqSource + ",!!0)Boolean`1";
    const string PostFirst = Linq + "First(" + LinqSource + ",System.Func`2<!!0,Boolean>)!!0`1";
    const string PostAll = Linq + "All" + WithPredicate;
    sealed record PostorderSearch(MethodRef Reference, int Limit) : NodeValue;

    static bool LinqOn(Callee call, string operation, string type) =>
        call is { ReferencedAssembly: "System.Linq", HasThis: false, MethodArgs: [var arg] } &&
        call.Key == operation && arg == type && DefinedBy(call, "System.Linq");

    static bool PostOrderOf(Callee call, string node) =>
        call is { HasThis: false, MethodArgs: [var arg], Key: "Prove::PostOrder(!!0)" + LinqSource + "`1" } && arg == node;

    static bool GenericEqualityOn(Callee call, string type) =>
        call is { HasThis: false, MethodArgs: [var arg],
            Key: "Microsoft.FSharp.Core.LanguagePrimitives/HashCompare::GenericEqualityIntrinsic(!!0,!!0)Boolean`1" } &&
        arg == type && FSharpMember(call);

    NodeFormula ReadPostorderSpec(MethodRef spec, List<Instruction> code, int pos, string node)
    {
        var m = spec.M;
        Instruction Take() => pos < code.Count ? code[pos++] : throw BadNodeSpec();
        void Expect(ILOpCode op) { if (Take().Code != op) throw BadNodeSpec(); }
        Callee Target(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        Callee CallAt() => Take() is { Code: ILOpCode.Call } x ? Target(x) : throw BadNodeSpec();
        void Nodes()
        {
            if (Take().Argument != 0 || !PostOrderOf(CallAt(), node)) throw BadNodeSpec();
        }
        void Assume()
        {
            if (CallAt() is not { HasThis: false, Key: "Prove::Assume(Boolean)Void" }) throw BadNodeSpec();
        }
        void Same()
        {
            var op = Take();
            if (op.Code == Ceq) return;
            if (op.Code != ILOpCode.Call || Target(op) is not
                { HasThis: false, Key: "System.Object::ReferenceEquals(Object,Object)Boolean" } same) throw BadNodeSpec();
            RequireFrameworkMember(same);
        }
        Nodes();
        if (!LinqOn(CallAt(), Linq + "LongCount(" + LinqSource + ")Int64`1", node) ||
            IntLiteral(Take()) is not int limit || limit is < 2 or > 1000000) throw BadNodeSpec();
        Expect(Conv_i8); Expect(Cgt); Expect(Ldc_i4_0); Expect(Ceq); Assume();

        // Dictionary equality and F# generic equality are identity only for
        // plain nodes. Rule out derived instances separately from IsTree.
        Nodes();
        MethodRef check;
        int input;
        if (pos < code.Count && code[pos].Code == Ldnull)
        {
            pos++;
            if (Take() is not { Code: Ldftn } fn || Take() is not { Code: Newobj } make ||
                Target(fn) is not { HasThis: false, Def: { } method, Sig.ParameterTypes: [var arg],
                    Sig.ReturnType: "Boolean" } test || arg != node || !FoldMethod(test) || method.M != m)
                throw BadNodeSpec();
            var create = Target(make);
            RequireFrameworkMember(create);
            if (create.Key != "System.Func`2::.ctor(Object,IntPtr)Void" || !create.TypeArgs.SequenceEqual([node, "Boolean"]))
                throw BadNodeSpec();
            check = method;
            input = 0;
            if (!LinqOn(CallAt(), PostAll, node)) throw BadNodeSpec();
        }
        else
        {
            check = ReadNodePredicate(spec, node, code, ref pos, false, PostAll);
            if (!LinqOn(Target(code[pos - 1]), PostAll, node)) throw BadNodeSpec();
            input = 1;
        }
        var body = NodeBody(check);
        if (body is [_, { Code: Box } box, ..] && m.TypeName(MetadataTokens.EntityHandle(box.Operand)) == node)
            body.RemoveAt(1);
        if (body is not [var item, { Code: Callvirt } get, { Code: Ldtoken } type, { Code: ILOpCode.Call } resolve,
            { Code: ILOpCode.Call } compare, { Code: Ret }] || item.Argument != input ||
            m.TypeName(MetadataTokens.EntityHandle(type.Operand)) != node ||
            Target(get).Key != "System.Object::GetType()System.Type" ||
            Target(resolve).Key != "System.Type::GetTypeFromHandle(System.RuntimeTypeHandle)System.Type") throw BadNodeSpec();
        RequireFrameworkMember(Target(get));
        RequireFrameworkMember(Target(resolve));
        var equality = Target(compare);
        if (equality.Key == "System.Type::op_Equality(System.Type,System.Type)Boolean") RequireFrameworkMember(equality);
        else if (!GenericEqualityOn(equality, "System.Type")) throw BadNodeSpec();
        Assume();
        for (int arg = 1; arg <= 2; arg++)
        {
            Nodes();
            if (Take().Argument != arg || !LinqOn(CallAt(), PostContains, node)) throw BadNodeSpec();
            Assume();
        }
        if (Take().Argument != 1 || Take().Argument != 2) throw BadNodeSpec();
        Same(); Expect(Ldc_i4_0); Expect(Ceq); Assume();
        MethodRef? ctor = null;
        if (pos < code.Count && code[pos].Code == Newobj)
        {
            var create = Target(Take());
            ctor = create.RequireDefinition();
            if (!IsCtor(ctor) || create.Sig.ParameterTypes.Length != 0) throw BadNodeSpec();
        }
        void Inputs()
        {
            if (Take().Argument != 0 || Take().Argument != 1 || Take().Argument != 2) throw BadNodeSpec();
        }
        Inputs();
        if (Take() is not { Code: ILOpCode.Call or Callvirt } invoke) throw BadNodeSpec();
        var target = Target(invoke);
        Inputs();
        var reference = CallAt();
        if (target.Def?.M != m || !DirectHelper(target) || !target.HasThis && invoke.Code == Callvirt ||
            reference.HasThis || reference.Def?.M != m || !FoldMethod(reference) || reference.Sig.ReturnType != node ||
            !reference.Sig.ParameterTypes.SequenceEqual([node, node, node])) throw BadNodeSpec();
        Same(); Expect(Ret);
        if (pos != code.Count) throw BadNodeSpec();
        return new(target, ctor, new PostorderSearch(reference.RequireDefinition(), limit), null, KeyOperation.None);
    }

    sealed partial class LinkProgram
    {
        // Evaluate the actual LINQ predicate for each possible membership
        // set. Only Contains can observe the sequence, and only on this node.
        bool[] MembershipPredicate(string node)
        {
            var filter = ReadPairFilter(node, node, node, PostFirst, postorder: true);
            return Enumerable.Range(0, 4).Select(set => filter.Predicate.TestMembership(filter, set, node)).ToArray();
        }

        bool TestMembership(Filter filter, int set, string node)
        {
            booleanQuery = treeQuery = true;
            var sequence = new Val("postorder", 0, null);
            var entry = new Path(Cond.True, new(S, _ => Nil)) { Slots = { [Input] = Id(3) } };
            bool Execute(Path path, Instruction op)
            {
                int at = code.IndexOf(op);
                if (op.Code == Ldfld)
                {
                    path.Pop(receiver: true);
                    path.Stack.Add(op.Operand == filter.End ? Id(1) : op.Operand == filter.Parameter ? Id(2) : throw Bad(at));
                }
                else if (op.Code == ILOpCode.Call && PostOrderOf(ResolveWork(op), node))
                {
                    if (path.Pop() != Id(3)) throw Bad(at);
                    path.Stack.Add(sequence);
                }
                else if (op.Code == ILOpCode.Call && LinqOn(ResolveWork(op), PostContains, node))
                {
                    if (path.Pop() is not { Width: 64, K: 1 or 2 } target || path.Pop() != sequence) throw Bad(at);
                    path.Stack.Add(Scalar((set & (int)target.K) == 0 ? 0 : 1));
                }
                else if (op.Code == Ceq && path.Stack.LastOrDefault()?.Width != 32 ||
                    op.Code is Beq or Beq_s or Bne_un or Bne_un_s or Cgt_un or
                    Bgt or Bgt_s or Bge or Bge_s or Blt or Blt_s or Ble or Ble_s) throw Bad(at);
                else return false;
                return true;
            }
            return Run(entry, 0, code.Count, true, Execute) is [{ Result: { Width: 32, K: 0 or 1 } value }]
                ? value.K == 1 : throw Bad(0);
        }
    }
}
