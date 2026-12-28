using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string HistoryType = "System.Collections.Generic.IEnumerable`1<Int64>";
    const string FrequencyType = DictionaryType + "<Int64,Int32>";
    sealed record BranchComparison(MethodRef Size, int Limit, MethodRef Reference) : NodeValue;

    // A recursive reference starts with a scalar and a singleton sequence.
    // The size bound applies to the whole tree, including the empty case.
    NodeFormula ReadBranchSpec(MethodRef spec, List<Instruction> code, int pos, string node)
    {
        var m = spec.M;
        Instruction Take() => pos < code.Count ? code[pos++] : throw BadNodeSpec();
        void Expect(ILOpCode op) { if (Take().Code != op) throw BadNodeSpec(); }
        Callee Target(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        Callee Invoke() => Take() is { Code: ILOpCode.Call } x ? Target(x) : throw BadNodeSpec();
        if (Take().Argument != 0 || Invoke() is not { HasThis: false, Def: { } size, Sig.ParameterTypes: [var arg],
            Sig.ReturnType: "Int64" } measure || arg != node || size.M != m || !FoldMethod(measure) ||
            IntLiteral(Take()) is not int limit || limit is < 1 or > 46340) throw BadNodeSpec();
        Expect(Conv_i8); Expect(Cgt); Expect(Ldc_i4_0); Expect(Ceq);
        if (Invoke() is not { HasThis: false, Key: "Prove::Assume(Boolean)Void" }) throw BadNodeSpec();
        MethodRef? ctor = null;
        if (pos < code.Count && code[pos].Code == Newobj)
        {
            var create = Target(Take());
            ctor = create.RequireDefinition();
            if (!IsCtor(ctor) || create.Sig.ParameterTypes.Length != 0) throw BadNodeSpec();
        }
        if (Take().Argument != 0 || Take().Argument != 1 || Take() is not { Code: ILOpCode.Call or Callvirt } call)
            throw BadNodeSpec();
        var target = Target(call);
        if (target.Def?.M != m || !DirectHelper(target) || !target.HasThis && call.Code == Callvirt ||
            Take().Argument != 0 || Take().Argument != 1) throw BadNodeSpec();
        Expect(Ldc_i4_0); Expect(Conv_i8); Expect(Ldc_i4_1);
        if (Take() is not { Code: Newarr } array || m.TypeName(MetadataTokens.EntityHandle(array.Operand)) != "System.Int64")
            throw BadNodeSpec();
        if (pos < code.Count && code[pos].Code == Dup)
        {
            pos++;
            Expect(Ldc_i4_0); Expect(Ldc_i4_0); Expect(Conv_i8); Expect(Stelem_i8);
        }
        var model = Invoke();
        if (model.HasThis || model.Def is not { } reference || reference.M != m || !FoldMethod(model) ||
            model.Sig.ReturnType != "Int32" || !model.Sig.ParameterTypes.SequenceEqual([node, "Int32", "Int64", HistoryType]))
            throw BadNodeSpec();
        Expect(Ceq); Expect(Ret);
        if (pos != code.Count) throw BadNodeSpec();
        return new(target, ctor, new BranchComparison(size, limit, reference), null, KeyOperation.None);
    }

    sealed partial class LinkProgram
    {
        // Bind captured arguments by field identity. No other object state
        // or overlapping storage may affect the visitor or the predicate.
        void CaptureFields(string owner, bool valueType, int first, string firstType, int second = -1, string? secondType = null)
        {
            var m = method.M;
            if (proof.world.Types.GetValueOrDefault(owner) is not var (module, handle) || module != m || first == second)
                throw Bad(0);
            var type = m.R.GetTypeDefinition(handle);
            if (type.BaseType.IsNil || m.TypeName(type.BaseType) != (valueType ? "System.ValueType" : "System.Object") ||
                (type.Attributes & (TypeAttributes.ExplicitLayout | TypeAttributes.Abstract)) != 0 ||
                type.GetGenericParameters().Count != 0 || type.GetFields().Count != (secondType == null ? 1 : 2) ||
                type.GetMethods().Any(h => m.R.GetString(m.R.GetMethodDefinition(h).Name) is ".cctor" or "Finalize"))
                throw Bad(0);
            foreach (var h in type.GetFields())
            {
                int token = MetadataTokens.GetToken(h);
                var field = m.R.GetFieldDefinition(h);
                if (field.Attributes.HasFlag(FieldAttributes.Static) || field.DecodeSignature(new TypeText(m), null) !=
                    (token == first ? firstType : token == second ? secondType : throw Bad(0))) throw Bad(0);
            }
        }

        const string SetFrequency = DictionaryMethods + "set_Item(!0,!1)Void";
        sealed record BranchVisitor(LinkProgram Program, int TargetField, int MapField);
        BranchVisitor ReadBranchVisitor(string node)
        {
            // The entry wrapper must seed exactly one zero and start at
            // the original root with a zero accumulator and the given parameter.
            // F# passes captured values as leading arguments. C# passes
            // one reference to a local struct containing the same values.
            if (code is [{ Code: Newobj } make, { StoresLocal: true } slot, { LoadsLocal: true } map,
                { Code: Ldc_i4_0 }, { Code: Conv_i8 }, { Code: Ldc_i4_1 }, { Code: Callvirt } seed, ..,
                var target, { LoadsLocal: true } table, var rootArg, { Code: Ldc_i4_0 }, { Code: Conv_i8 },
                { Code: ILOpCode.Call } invoke, { Code: Ret }])
            {
                if (slot.Local != map.Local || slot.Local != table.Local || Load(target) != Second ||
                    Load(rootArg) != Input || code.Count != 14 && (code.Count != 18 || Load(code[7]) != Second ||
                    !code[8].StoresLocal || code[8].Local == slot.Local || !code[9].LoadsLocal ||
                    code[9].Local != slot.Local || !code[10].StoresLocal || code[10].Local == slot.Local)) throw Bad(0);
                Framework(make, DictionaryMethods + ".ctor()Void", "Int64", "Int32");
                Framework(seed, SetFrequency, "Int64", "Int32");
                return new(SequenceHelper(invoke, "Int32", "Int32", FrequencyType, node, "Int64"), 0, 0);
            }
            if (code is not [{ Code: Ldloca or Ldloca_s } address, var input, { Code: Stfld } parameter,
                { Code: Ldloca or Ldloca_s } init, { Code: Newobj } create, { Code: Dup }, { Code: Ldc_i4_0 },
                { Code: Conv_i8 }, { Code: Ldc_i4_1 }, { Code: Callvirt } insert, { Code: Stfld } dictionary,
                var tree, { Code: Ldc_i4_0 }, { Code: Conv_i8 }, { Code: Ldloca or Ldloca_s } closure,
                { Code: ILOpCode.Call } call, { Code: Ret }] || Load(input) != Second || Load(tree) != Input ||
                address.Operand != init.Operand || address.Operand != closure.Operand) throw Bad(0);
            Framework(create, DictionaryMethods + ".ctor()Void", "Int64", "Int32");
            Framework(insert, SetFrequency, "Int64", "Int32");
            var m = method.M;
            var signature = m.Pe.GetMethodBody(m.R.GetMethodDefinition(method.H).RelativeVirtualAddress).LocalSignature;
            if (signature.IsNil || address.Operand != 0 ||
                m.R.GetStandaloneSignature(signature).DecodeLocalSignature(new TypeText(m), null) is not [var owner])
                throw Bad(0);
            CaptureFields(owner, true, parameter.Operand, "Int32", dictionary.Operand, FrequencyType);
            var fn = ResolveWork(call);
            if (fn is not { Def: { } impl, HasThis: false, TypeArgs: [], MethodArgs: [], Sig.ReturnType: "Int32" } ||
                impl.M != m || DeclaringType(impl) != DeclaringType(method) ||
                !fn.Sig.ParameterTypes.SequenceEqual([node, "Int64", owner + "&"]) ||
                !m.R.GetMethodDefinition(impl.H).Attributes.HasFlag(MethodAttributes.Static)) throw Bad(0);
            return new(new(proof, impl, proof.NodeBody(impl), link, false), parameter.Operand, dictionary.Operand);
        }
    }
}
