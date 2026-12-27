using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string LongCountPredicate = Linq + "LongCount(" + LinqSource + ",System.Func`2<!!0,Boolean>)Int64`1";
    enum Reduction { All, Any, Minimum, Maximum, Count, Height }
    sealed record TreeAggregate(Reduction Operation, string? Key = null, int Empty = 0,
        string? Comparison = null, MethodRef? Iterator = null, MethodRef? Predicate = null, int HeightLimit = 0) : NodeValue
    {
        public string ResultType => Operation switch
        {
            Reduction.Count => "Int64",
            Reduction.Minimum or Reduction.Maximum or Reduction.Height => "Int32",
            _ => "Boolean"
        };
    }

    // TreeKeys removes duplicates, so only idempotent reductions may use
    // that snapshot. Counting needs a traversal yielding each node once.
    NodeFormula? TreeAggregateSpec(MethodRef spec, List<Instruction> code, int pos, string node, NodeCapture? capture)
    {
        var m = spec.M;
        Callee Target(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        NodeFormula Formula(Instruction call, TreeAggregate aggregate) =>
            new(Target(call), null, aggregate, null, KeyOperation.None);
        // The Int64 marker counts nodes, so the precondition itself cannot
        // wrap. Accept an Int32 result only with a representable upper bound.
        bool Height(Instruction x) => Target(x) is
            { Key: HeightMarker, HasThis: false, MethodArgs: [var type] } && type == node;
        if (capture == null && code.Skip(pos).ToArray() is [
            { Argument: 0 }, { Code: ILOpCode.Call } bound, var limit, { Code: Conv_i8 },
            { Code: Cgt }, { Code: Ldc_i4_0 }, { Code: Ceq }, { Code: ILOpCode.Call } assume,
            ..] && Height(bound) && IntLiteral(limit) is int max && max >= 1 &&
            Target(assume) is { Key: "Prove::Assume(Boolean)Void", HasThis: false })
        {
            pos += 8;
            MethodRef? ctor = null;
            if (pos < code.Count && code[pos].Code == Newobj)
            {
                var createReceiver = Target(code[pos++]);
                ctor = createReceiver.RequireDefinition();
                if (!IsCtor(ctor) || createReceiver.Sig.ParameterTypes.Length != 0) throw BadNodeSpec();
            }
            if (code.Skip(pos).ToArray() is not [
                { Argument: 0 }, { Code: ILOpCode.Call or Callvirt } invokeHeight, { Code: Conv_i8 },
                { Argument: 0 }, { Code: ILOpCode.Call } height, { Code: Ceq }, { Code: Ret }] ||
                !Height(height) || ctor == null && invokeHeight.Code == Callvirt) throw BadNodeSpec();
            return new(Target(invokeHeight), ctor, new TreeAggregate(Reduction.Height, HeightLimit: max),
                null, KeyOperation.None);
        }

        Reduction Quantifier(Instruction call, string type)
        {
            var op = Target(call);
            if (!LinqPredicate(op) || !op.MethodArgs.SequenceEqual([type])) throw BadNodeSpec();
            return op.Key == Linq + "All" + WithPredicate ? Reduction.All : Reduction.Any;
        }

        if (code.Skip(pos).ToArray() is [{ Argument: 0 }, { Code: Ldstr } name, { Code: ILOpCode.Call } snapshot,
            { StoresLocal: true } saved, { Argument: 0 }, ..] &&
            Target(snapshot) is { Key: TreeKeysMarker, HasThis: false, MethodArgs: [var item] } && item == node)
        {
            string field = m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(name.Operand)));
            var tail = code.Skip(pos + 5).ToArray();
            if (capture != null && saved.Local != 0 && tail is [
                { LoadsLocal: true, Local: 0 }, { Code: Ldfld } input, { Code: ILOpCode.Call } invoke,
                { LoadsLocal: true } keys, { LoadsLocal: true, Local: 0 }, { Code: Ldftn } fn, { Code: Newobj } create,
                { Code: ILOpCode.Call } quantify, { Code: Ceq }, { Code: Ret }] &&
                input.Operand == capture.Field && keys.Local == saved.Local)
            {
                var selector = ReadSelector(m, "Int32", capture, fn, create);
                var body = NodeBody(selector.Method);
                if (body is not [{ Argument: 1 }, { Argument: 0 }, { Code: Ldfld } pivot,
                        { Code: Clt or Cgt or Ceq } cmp, .., { Code: Ret }] || pivot.Operand != capture.Field ||
                    body.Count != 5 && body is not [_, _, _, _, { Code: Ldc_i4_0 }, { Code: Ceq }, _])
                    throw new Unsupported("expected a signed key comparison against the captured argument");
                string comparison = (cmp.Code, body.Count == 5) switch
                {
                    (Clt, true) => "bvslt", (Clt, false) => "bvsge",
                    (Cgt, true) => "bvsgt", (Cgt, false) => "bvsle",
                    (_, true) => "=", _ => "distinct"
                };
                return Formula(invoke, new(Quantifier(quantify, "Int32"), field, Comparison: comparison));
            }
            if (capture == null && tail is [{ Code: ILOpCode.Call } query, { LoadsLocal: true } load,
                var empty, { Code: ILOpCode.Call } fallback, { Code: ILOpCode.Call } reduce, { Code: Ceq }, { Code: Ret }] &&
                load.Local == saved.Local && IntLiteral(empty) is int sentinel &&
                Target(fallback) is { ReferencedAssembly: "System.Linq", HasThis: false, MethodArgs: ["Int32"],
                    Key: Linq + "DefaultIfEmpty(" + LinqSource + ",!!0)" + LinqSource + "`1" } &&
                Target(reduce) is { ReferencedAssembly: "System.Linq", HasThis: false, MethodArgs: [], Key: var key })
            {
                const string source = "(System.Collections.Generic.IEnumerable`1<Int32>)Int32";
                var op = key switch
                {
                    Linq + "Max" + source => Reduction.Maximum,
                    Linq + "Min" + source => Reduction.Minimum,
                    _ => throw BadNodeSpec()
                };
                return Formula(query, new(op, field, sentinel));
            }
            throw BadNodeSpec();
        }

        if (capture != null || code.Skip(pos).ToArray() is not [
            { Argument: 0 }, { Code: ILOpCode.Call } algorithm, { Argument: 0 }, { Code: ILOpCode.Call } walk,
            { Code: Ldsfld }, .., { Code: ILOpCode.Call } consumer, { Code: Ceq }, { Code: Ret }]) return null;
        if (Target(walk) is not { HasThis: false, Def: { } iterator, MethodArgs: [], TypeArgs: [],
            Sig.ParameterTypes: [var arg], Sig.ReturnType: var result } || arg != node || iterator.M != m ||
            result != $"System.Collections.Generic.IEnumerable`1<{node}>") throw BadNodeSpec();
        pos += 4;
        var lambda = ReadNodePredicate(spec, node, code, ref pos, indexed: false);
        if (pos != code.Count - 2) throw BadNodeSpec();
        var operation = Target(consumer) is { ReferencedAssembly: "System.Linq", HasThis: false,
            Key: LongCountPredicate, MethodArgs: [var type] } && type == node
            ? Reduction.Count : Quantifier(consumer, node);
        return Formula(algorithm, new(operation, Iterator: iterator, Predicate: lambda));
    }
}
