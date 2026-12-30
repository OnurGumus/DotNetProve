using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        static readonly Val MapArg = new("frequencies", 0, null), CaptureArg = new("capture", 0, null),
            History = new("history", 0, null), Extended = new("extended history", 0, null);

        // One straight-line block after the null guard. All mutations are
        // explicit dictionary writes. No branches can depend on an unmodeled
        // distinction such as a stored zero versus a missing entry.
        Path BranchBlock(Path entry, int start, bool returns, Func<Path, Instruction, bool> operation)
        {
            booleanQuery = treeQuery = true;
            bool Execute(Path st, Instruction x)
            {
                if (x.Argument == 3) st.Stack.Add(st.Get(Fourth));
                else if (operation(st, x)) return true;
                else if (x.Code is ILOpCode.Call or Callvirt or Stfld or Ldnull or Cgt_un || x.Code.IsBranch() ||
                    x.Code == Ceq && !instance || x.Code == Ret && x != code[^1]) throw Bad(code.IndexOf(x));
                else return false;
                return true;
            }
            if (code[^1].Code != Ret || FoldPaths(entry, null, "", 0, null, 32, true, start,
                code.Count - (returns ? 0 : 1), returns, Execute) is not [var result]) throw Bad(0);
            return result;
        }

        // Check both outcomes of TryGetValue and the exact out variable.
        void ReadFrequency()
        {
            int start = code is [{ Code: Ldc_i4_0 }, { StoresLocal: true }, ..] ? 2 : 0;
            if (code.Skip(start).ToArray() is not [{ Argument: 0 }, { Argument: 1 },
                { Code: Ldloca or Ldloca_s } address, { Code: Callvirt } lookup, var branch, var first,
                { Code: Ret }, var second, { Code: Ret }] || branch.Target != second.Pc) throw Bad(0);
            Framework(lookup, TryGetDictionaryValue, "Int64", "Int32");
            if (branch.Code is Brtrue or Brtrue_s) (first, second) = (second, first);
            else if (branch.Code is not (Brfalse or Brfalse_s)) throw Bad(0);
            if (!first.LoadsLocal || first.Local != address.Operand || second.Code != Ldc_i4_0) throw Bad(0);
        }

        sealed class MapAccess
        {
            public Val? Lookup;
            public int Writes;
        }

        // Execute the same operations whether the compiler inlined them or
        // kept the dictionary update and arithmetic in separate helpers.
        bool Access(Path path, Instruction op, MapAccess access, bool helper = false)
        {
            if (op.Code is not (ILOpCode.Call or Callvirt)) return false;
            int at = code.IndexOf(op);
            var call = ResolveWork(op);
            if (op.Code == Callvirt)
            {
                bool write = call.Key == SetFrequency;
                Framework(op, write ? SetFrequency : DictionaryMethods + "get_Item(!0)!1", "Int64", "Int32");
                var value = write ? path.Pop() : null;
                var key = path.Pop();
                if (key.Width != 64 || path.Pop() != MapArg) throw Bad(at);
                if (value != null)
                {
                    if (value.Width != 32 || ++access.Writes > 2) throw Bad(at);
                    path.Heap = path.Heap.Write(key, value);
                }
                else
                {
                    var count = path.Heap.Read(key);
                    // A positive multiplicity always witnesses presence.
                    if (example != null && count.K == 0) throw new Unsupported("inconclusive dictionary replay");
                    RequireStep(path, Lt(Scalar(0), count), at, "dictionary key may be absent");
                    path.Stack.Add(count);
                }
                return true;
            }
            var b = path.Pop();
            var a = path.Pop();
            if (call.Sig.ReturnType == "Int32")
            {
                if (a != MapArg || b.Width != 64) throw Bad(at);
                SequenceHelper(op, "Int32", FrequencyType, "Int64").ReadFrequency();
                if (!helper) access.Lookup ??= b;
                path.Stack.Add(path.Heap.Read(b));
                return true;
            }
            if (helper) throw Bad(at);
            bool scalar = call.Sig.ReturnType == "Int64";
            if (scalar ? a.Width != 64 || b.Width != 32 : a != MapArg || b.Width != 64) throw Bad(at);
            var fn = scalar ? SequenceHelper(op, "Int64", "Int64", "Int32") :
                SequenceHelper(op, "Void", FrequencyType, "Int64");
            fn.example = example;
            var block = fn.BranchBlock(PairFrame(a, b, path.Heap, path.Guard), 0, scalar,
                (st, x) => fn.Access(st, x, access, true));
            path.Guard = block.Guard;
            path.Heap = block.Heap;
            if (scalar) path.Stack.Add(block.Result!);
            return true;
        }

        sealed record Filter(LinkProgram Predicate, int End, int Parameter);

        // Resolve Count(source, predicate), including the constructor and
        // both captured fields. The predicate itself runs on arbitrary items.
        Filter ReadFilter()
        {
            return ReadPairFilter("Int64", "Int64", "Int32",
                Linq + "Count(" + LinqSource + ",System.Func`2<!!0,Boolean>)Int32`1");
        }

        MethodRef ReadFilterBody(string element, string operation, out List<Instruction> source)
        {
            if (code is not [.., { Code: Ldftn } fn, { Code: Newobj } create, { Code: ILOpCode.Call } call, { Code: Ret }] ||
                !proof.LinqOn(ResolveWork(call), operation, element) ||
                ResolveWork(fn) is not { HasThis: true, Def: { } body, Sig.ParameterTypes: [var arg],
                    Sig.ReturnType: "Boolean" } lambda || arg != element || body.M != method.M ||
                !proof.FoldMethod(lambda)) throw Bad(0);
            Framework(create, "System.Func`2::.ctor(Object,IntPtr)Void", element, "Boolean");
            source = code.Take(code.Count - 4).ToList();
            return body;
        }

        Filter ReadPairFilter(string element, string first, string second, string operation, bool postorder = false)
        {
            var body = ReadFilterBody(element, operation, out var source);
            if (postorder)
            {
                int at = source.FindIndex(x => x.Argument == 0) + 1;
                if (at == 0 || at >= source.Count || source[at].Code != ILOpCode.Call ||
                    !PostOrderOf(ResolveWork(source[at]), element)) throw Bad(0);
                source.RemoveAt(at);
            }
            int end, parameter;
            if (source is [{ Code: Newobj } alloc, { StoresLocal: true } save, { LoadsLocal: true } load,
                { Argument: 1 }, { Code: Stfld } a, { LoadsLocal: true } reload, { Argument: 2 }, { Code: Stfld } b,
                { Argument: 0 }, { LoadsLocal: true } receiver])
            {
                var ctor = ResolveWork(alloc);
                if (ctor.Def is not { } init || !IsCtor(init) || init.M != method.M || ctor.Sig.ParameterTypes.Length != 0 ||
                    DeclaringType(init) != DeclaringType(body) || load.Local != save.Local || reload.Local != save.Local ||
                    receiver.Local != save.Local) throw Bad(0);
                proof.RequireEmptyConstructor(init);
                (end, parameter) = (a.Operand, b.Operand);
            }
            else if (source is [{ Argument: 0 }, { Argument: 1 }, { Argument: 2 }, { Code: Newobj } construct])
            {
                var ctor = ResolveWork(construct);
                if (ctor.Def is not { } init || !IsCtor(init) || init.M != method.M ||
                    !ctor.Sig.ParameterTypes.SequenceEqual([first, second]) || DeclaringType(init) != DeclaringType(body) ||
                    proof.NodeBody(init) is not [{ Argument: 0 }, { Argument: 1 }, { Code: Stfld } x,
                        { Argument: 0 }, { Argument: 2 }, { Code: Stfld } y, { Argument: 0 },
                        { Code: ILOpCode.Call } parent, { Code: Ret }]) throw Bad(0);
                var baseCall = ResolveWork(parent);
                proof.RequireFrameworkMember(baseCall);
                if (baseCall.Key != "System.Object::.ctor()Void") throw Bad(0);
                (end, parameter) = (x.Operand, y.Operand);
            }
            else throw Bad(0);
            CaptureFields(DeclaringType(body), false, end, first, parameter, second);
            return new(new(proof, body, proof.NodeBody(body), link, true), end, parameter);
        }

        Val EvaluateFilter(Filter filter, Path caller, Val item, Val end, Val parameter)
        {
            var fn = filter.Predicate;
            fn.example = example;
            var path = new Path(caller.Guard, caller.Heap) { Slots = { [Input] = item } };
            var block = fn.BranchBlock(path, 0, true, (st, x) =>
            {
                if (x.Code != Ldfld) return false;
                st.Pop(receiver: true);
                st.Stack.Add(x.Operand == filter.End ? end : x.Operand == filter.Parameter ? parameter : throw Bad(0));
                return true;
            });
            caller.Guard = block.Guard;
            return block.Result!;
        }
    }
}
