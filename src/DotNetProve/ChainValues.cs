using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string SameValuesMarker = "Prove::SameValues(!!0,String,Int32[])Boolean`1";
    const string TreeSizeMarker = "Prove::TreeSize(!!0)Int64`1";
    const string SameLeafValuesMarker = "Prove::SameLeafValues(!!0,String,Int32[])Boolean`1";
    sealed record ValueCopy(string Field, int Limit) : NodeValue;

    NodeFormula? ValueCopySpec(Module module, List<Instruction> code, int pos, string node, bool tree)
    {
        Callee Target(Instruction x) => world.Resolve(module, MetadataTokens.EntityHandle(x.Operand));
        var tail = code.Skip(pos).ToArray();
        if (tail is not [{ Argument: 0 }, { Code: ILOpCode.Call } nodes, ..] ||
            Target(nodes) is not { HasThis: false, MethodArgs: [var source] } marker || source != node ||
            marker.Key != (tree ? TreeSizeMarker : NodesMarker)) return null;
        if (!tree)
        {
            if (tail is not [_, _, { Code: ILOpCode.Call } count, ..] ||
                Target(count) is not { Key: Linq + "LongCount(" + LinqSource + ")Int64`1",
                    ReferencedAssembly: "System.Linq", HasThis: false, MethodArgs: [var element] } || element != node)
                return null;
        }
        if (tail.Skip(tree ? 2 : 3).ToArray() is not [
            var limit, { Code: Conv_i8 }, { Code: Cgt }, { Code: Ldc_i4_0 }, { Code: Ceq },
            { Code: ILOpCode.Call } assume, { Argument: 0 }, { Code: Ldstr } field, { Argument: 0 },
            { Code: ILOpCode.Call } copy, { Code: ILOpCode.Call } compare, { Code: Ret }] ||
            Target(compare) is not { HasThis: false, MethodArgs: [var item] } check || item != node ||
            check.Key != (tree ? SameLeafValuesMarker : SameValuesMarker)) return null;
        if (Target(assume) is not { Key: "Prove::Assume(Boolean)Void", HasThis: false } ||
            IntLiteral(limit) is not int max || max is < 1 or > 0x7fefffff)
            throw BadNodeSpec();
        string key = module.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(field.Operand)));
        return new(Target(copy), null, new ValueCopy(key, max), null, KeyOperation.None);
    }

    sealed partial class LinkProgram
    {
        void BufferCall(Instruction x, string signature, string collection = ChildList, string type = "Int32")
        {
            var callee = proof.world.Resolve(method.M, MetadataTokens.EntityHandle(x.Operand));
            proof.RequireFrameworkMember(callee);
            if (!callee.HasThis || callee.Key != collection + "::" + signature ||
                !callee.TypeArgs.SequenceEqual([type]) || callee.MethodArgs.Length != 0)
                throw Bad(code.IndexOf(x));
        }

        // Induct on the unvisited suffix. The buffer contains precisely
        // the fields before the cursor. Only one append and the link read
        // can advance that state. Check both the empty and nonempty exits.
        public void VerifyValueCopy(int key, int limit)
        {
            ReadLoop();
            if (instance || jump != 4 || code.Take(jump).ToArray() is not [
                    { Code: Newobj } create, { StoresLocal: true } buffer, { Argument: 0 }, { StoresLocal: true } save] ||
                save.Local != cursor || buffer.Local == cursor ||
                code.Skip(exit).ToArray() is not [
                    { LoadsLocal: true } load, { Code: Callvirt } result, { Code: Ret }] || load.Local != buffer.Local)
                throw Bad(0);
            BufferCall(create, ".ctor()Void");
            BufferCall(result, "ToArray()!0[]");
            var list = Id(3);
            var current = Id(1);
            void Step(Val next, Val field)
            {
                var state = new Path(Cond.True, new(S, _ => next))
                {
                    Slots = new() { [buffer.Local] = list, [cursor] = current }
                };
                bool Execute(Path st, Instruction x)
                {
                    if (x.Code == Ldfld)
                    {
                        if (st.Pop() != current) throw Bad(code.IndexOf(x));
                        st.Stack.Add(x.Operand == link ? next : x.Operand == key ? field : throw Bad(code.IndexOf(x)));
                    }
                    else if (IntLiteral(x) is int literal) st.Stack.Add(Smt.Const(unchecked((uint)literal), 32));
                    else if (x.Code == Callvirt)
                    {
                        BufferCall(x, "Add(!0)Void");
                        var item = st.Pop();
                        if (st.Pop() != list || item.Width != 32 || st.Written) throw Bad(code.IndexOf(x));
                        st.Written = true;
                        Check(st.Guard, Eq(item, field), code.IndexOf(x), "incorrect value appended");
                    }
                    else return false;
                    return true;
                }
                foreach (var path in Run(state, header, test, false, Execute))
                {
                    if (!path.Written || path.Get(buffer.Local) != list || path.Get(cursor) != next)
                        throw new Unsupported("expected one append and one advance along the selected link");
                }
            }

            foreach (uint value in new uint[] { 0, 1 })
            {
                example = $"singleton with value {value}";
                Step(Nil, Smt.Const(value, 32));
                if (failed) return;
            }
            example = null;
            if (!Projection) proof._bodyPaths.Add(Cond.True);
            var arbitrary = S.Fresh($"node_value{proof._results++}", 32);
            Step(Nil, arbitrary);
            if (limit > 1) Step(Id(2), arbitrary);
        }
    }
}
