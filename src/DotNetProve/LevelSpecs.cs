using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string LevelsMarker = "Prove::TreeLevels(!!0,String)Int32[][]`1";
    const string SelectRows = Linq + "Select(" + LinqSource + ",System.Func`2<!!0,!!1>)System.Collections.Generic.IEnumerable`1<!!1>`2";
    const string IntRowSignature = "(System.Collections.Generic.IEnumerable`1<Int32>)Int32";
    enum RowOperation { First, Last, Sum, Min, Max, Length }
    sealed record LevelQuery(string Key, int Limit, bool Nonempty, int Low, int High,
        RowOperation Map, RowOperation? Winner) : NodeValue
    {
        public string ResultType => Winner == null ? "System.Collections.Generic.IList`1<Int32>" : "Int32";
    }

    // The snapshot supplies rows, never an answer. Decode the actual LINQ
    // operations, including the bodies of the selectors and the returned
    // comparison. Reject a different array, field, overload or delegate.
    NodeFormula? ReadLevelSpec(MethodRef spec, List<Instruction> code, int pos, string node)
    {
        var m = spec.M;
        Callee Target(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        if (code.Skip(pos).Take(3).ToArray() is not [{ Argument: 0 }, { Code: Ldstr } key, { Code: ILOpCode.Call } marker] ||
            Target(marker) is not { HasThis: false, Key: LevelsMarker, MethodArgs: [var type] } || type != node) return null;
        string field = m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(key.Operand)));
        pos += 3;
        Unsupported Bad() => new("unsupported tree level expression at " + Short(spec.Key) +
            (pos < code.Count ? $" IL_{code[pos].Pc:x4}" : " return"));
        Instruction Take() => pos < code.Count ? code[pos++] : throw Bad();
        bool At(ILOpCode op) => pos < code.Count && code[pos].Code == op;
        Instruction Op(ILOpCode op) => At(op) ? Take() : throw Bad();
        int Number() => IntLiteral(Take()) ?? throw Bad();
        Callee Invoke() => Target(Op(ILOpCode.Call));
        void Assume()
        {
            if (Invoke() is not { HasThis: false, Key: "Prove::Assume(Boolean)Void" }) throw Bad();
        }
        void LinqCall(Callee call, string name, params string[] args)
        {
            if (call.ReferencedAssembly != "System.Linq" || call.Key != Linq + name || call.HasThis ||
                !call.MethodArgs.SequenceEqual(args)) throw Bad();
        }
        void Load(int index)
        {
            if (Take() is not { LoadsLocal: true } x || x.Local != index) throw Bad();
        }
        int rows = pos < code.Count && code[pos].StoresLocal ? Take().Local : -1;
        void Rows(bool consume = false)
        {
            if (rows >= 0) Load(rows);
            else if (!consume) Op(Dup);
        }

        // C# caches a compiler-generated lambda. F# also binds an ordinary
        // framework method directly when no wrapper is necessary.
        RowOperation Selector(string operation)
        {
            string result = operation == "Sum" ? "Int64" : "Int32";
            string consumer = operation switch
            {
                "Select" => SelectRows,
                "Sum" => Linq + "Sum(" + LinqSource + ",System.Func`2<!!0,Int64>)Int64`1",
                _ => Linq + operation + WithProjection + "Int32`1"
            };
            Callee fn, ctor;
            if (At(Ldsfld))
            {
                var start = code[pos];
                var reader = m.Pe.GetMethodBody(m.R.GetMethodDefinition(spec.H).RelativeVirtualAddress).GetILReader();
                reader.Offset = start.End;
                if (!CachedDelegate(spec, start.Pc, start.Operand, ref reader, out var cached, consumer) ||
                    cached.Del is not { Target: not null, Fn: var method } || method.M != m || pos + 9 >= code.Count ||
                    code[pos + 9].Pc != reader.Offset) throw Bad();
                fn = Target(code[pos + 5]);
                ctor = Target(code[pos + 6]);
                if (fn.Def != method || !fn.HasThis) throw Bad();
                pos += 9;
            }
            else
            {
                Op(Ldnull);
                fn = Target(Op(Ldftn));
                ctor = Target(Op(Newobj));
                if (fn.HasThis) throw Bad();
            }
            RequireFrameworkMember(ctor);
            if (ctor.Key != "System.Func`2::.ctor(Object,IntPtr)Void" ||
                !ctor.TypeArgs.SequenceEqual(["Int32[]", result])) throw Bad();
            var call = Invoke();
            if (call.Key != consumer || call.HasThis || call.ReferencedAssembly != "System.Linq" ||
                !call.MethodArgs.SequenceEqual(operation == "Select" ? ["Int32[]", "Int32"] : ["Int32[]"])) throw Bad();
            if (fn.Def is { } local && local.M == m)
            {
                if (!fn.HasThis && !FoldMethod(fn) || fn.Sig.ParameterTypes is not ["Int32[]"] || fn.Sig.ReturnType != result ||
                    fn.TypeArgs.Length != 0 || fn.MethodArgs.Length != 0) throw Bad();
                var body = NodeBody(local);
                if (body[0].Argument != (fn.HasThis ? 1 : 0)) throw Bad();
                if (result == "Int64" && body is [_, { Code: Ldlen }, { Code: Conv_i4 }, { Code: Conv_i8 }, { Code: Ret }])
                    return RowOperation.Length;
                if (body is not [_, { Code: ILOpCode.Call } inner, { Code: Ret }]) throw Bad();
                fn = Target(inner);
            }
            if (result != "Int32" || fn.HasThis || fn.ReferencedAssembly != "System.Linq") throw Bad();
            return (fn.Key, fn.MethodArgs) switch
            {
                (Linq + "First(" + LinqSource + ")!!0`1", ["Int32"]) => RowOperation.First,
                (Linq + "Last(" + LinqSource + ")!!0`1", ["Int32"]) => RowOperation.Last,
                (Linq + "Sum" + IntRowSignature, []) => RowOperation.Sum,
                (Linq + "Min" + IntRowSignature, []) => RowOperation.Min,
                (Linq + "Max" + IntRowSignature, []) => RowOperation.Max,
                _ => throw Bad()
            };
        }

        Rows();
        bool nonempty = At(Ldlen);
        if (nonempty)
        {
            Op(Ldlen);
            if (At(Conv_i4)) { Take(); Op(Ldc_i4_0); Op(Cgt); }
            else { Op(Ldc_i4_0); Op(Cgt_un); }
            Assume();
            Rows();
        }
        if (Selector("Sum") != RowOperation.Length) throw Bad();
        int limit = Number();
        if (limit <= 0) throw Bad();
        Op(Conv_i8); Op(Cgt); Op(Ldc_i4_0); Op(Ceq); Assume();
        int Bound(RowOperation op)
        {
            Rows();
            if (Selector(op.ToString()) != op) throw Bad();
            int bound = Number();
            Op(op == RowOperation.Min ? Clt : Cgt); Op(Ldc_i4_0); Op(Ceq); Assume();
            return bound;
        }
        int low = int.MinValue, high = int.MaxValue;
        if (nonempty)
        {
            low = Bound(RowOperation.Min);
            high = Bound(RowOperation.Max);
            if (high < low) throw Bad();
        }

        MethodRef? ctor = null;
        Callee Query()
        {
            if (At(Newobj))
            {
                var create = Target(Take());
                ctor = create.RequireDefinition();
                if (!IsCtor(ctor) || create.Sig.ParameterTypes.Length != 0) throw Bad();
            }
            if (Take().Argument != 0 || Take() is not { Code: ILOpCode.Call or Callvirt } site) throw Bad();
            var callee = Target(site);
            if (callee.Def?.M != m || !DirectHelper(callee)) throw Bad();
            return callee;
        }
        Callee target;
        RowOperation map;
        RowOperation? winner = null;
        if (At(Newobj) || pos < code.Count && code[pos].Argument == 0)
        {
            if (rows < 0) throw Bad();
            target = Query();
            Rows();
            map = Selector("Select");
            LinqCall(Invoke(), "SequenceEqual(" + LinqSource + "," + LinqSource + ")Boolean`1", "Int32");
        }
        else
        {
            if (!nonempty) throw Bad();
            Rows(consume: true);
            map = Selector("Select");
            LinqCall(Invoke(), "ToArray(" + LinqSource + ")!!0[]`1", "Int32");
            if (Take() is not { StoresLocal: true } saved) throw Bad();
            target = Query();
            Load(saved.Local); Load(saved.Local);
            var extremum = Invoke();
            winner = extremum.Key == Linq + "Min" + IntRowSignature ? RowOperation.Min : RowOperation.Max;
            LinqCall(extremum, winner + IntRowSignature);
            var index = Invoke();
            RequireFrameworkMember(index);
            if (index is not { HasThis: false, Key: "System.Array::IndexOf(!!0[],!!0)Int32`1", MethodArgs: ["Int32"] }) throw Bad();
            Op(Ldc_i4_1); Op(Add); Op(Ceq);
        }
        Op(Ret);
        if (pos != code.Count || winner == null && map is not (RowOperation.First or RowOperation.Last) ||
            winner != null && map != RowOperation.Sum) throw Bad();
        return new(target, ctor, new LevelQuery(field, limit, nonempty, low, high, map, winner), null, KeyOperation.None);
    }
}
