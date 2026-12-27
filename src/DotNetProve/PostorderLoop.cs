using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        sealed record PostLoop(int Start, int End, int Stack, int Table, int Item, int Answer,
            string Tuple, string Key, string Node);

        // A work item consists of a node and a flag. Check how the root
        // is scheduled, how a pop binds the item, and how the loop exits.
        PostLoop ReadPostLoop(string node)
        {
            bool fs = method.M.IsFSharp;
            string tuple = fs ? "System.Tuple`2" : "System.ValueTuple`2";
            string itemType = tuple + "<" + node + ",Boolean>";
            string key = fs ? ValueOptionType + "<" + node + ">" : node;
            if (code is not [{ Code: Newobj } map, { StoresLocal: true } table, { Code: Newobj } create,
                { StoresLocal: true } stack, { LoadsLocal: true } pending, var initial, { Code: Ldc_i4_0 },
                { Code: Newobj } work, { Code: Callvirt } push, ..] || Load(initial) != Input ||
                pending.Local != stack.Local || stack.Local == table.Local) throw Bad(0);
            Framework(map, DictionaryMethods + ".ctor()Void", key, "Int32");
            Framework(create, StackType + "::.ctor()Void", itemType);
            Framework(work, TupleInit(tuple, 2), node, "Boolean");
            Framework(push, StackType + "::Push(!0)Void", itemType);
            int start, end, item, answer = -1;
            if (!fs)
            {
                if (code.Skip(9).ToArray() is not [{ LoadsLocal: true } source, { Code: Ldloca or Ldloca_s } addr,
                    { Code: Callvirt } pop, { Code: Brfalse or Brfalse_s } empty, .., { Code: Br or Br_s },
                    { Code: Ldstr } error, { Code: Newobj }, { Code: Throw }] ||
                    source.Local != stack.Local || empty.Target != error.Pc) throw Bad(9);
                Framework(pop, TryPop, itemType);
                item = addr.Operand;
                start = 13;
                end = code.Count - 3;
                // Redirect only jumps to TryPop to the end of this step.
                for (int j = start; j < end; j++)
                    if (code[j].Code.IsBranch())
                    {
                        if (code[j].Target == source.Pc) code[j] = code[j] with { Target = error.Pc };
                        else if (code[j].Target < code[start].Pc || code[j].Target >= error.Pc) throw Bad(j);
                    }
            }
            else
            {
                if (code.Skip(9).ToArray() is not [{ Code: Ldnull }, { StoresLocal: true } save, { Code: Br or Br_s } enter,
                    { LoadsLocal: true } source, { Code: Callvirt } pop, { StoresLocal: true } bind, ..] ||
                    source.Local != stack.Local) throw Bad(0);
                Framework(pop, StackType + "::Pop()!0", itemType);
                answer = save.Local;
                item = bind.Local;
                start = 15;
                end = code.FindIndex(x => x.Pc == enter.Target);
                if (end <= start || answer == item || answer == stack.Local || answer == table.Local) throw Bad(0);
                header = 12;
                condition = code.FindIndex(end, x => x.Code.IsBranch() && x.Target == source.Pc);
                if (condition < 0) throw Bad(end);
                CheckPostGuard(end, stack.Local, table.Local, answer, node, itemType);
            }
            if (item == stack.Local || item == table.Local) throw Bad(0);
            return new(start, end, stack.Local, table.Local, item, answer, itemType, key, node);
        }

        // Evaluate the guard with empty and nonempty stacks. Its only
        // observation of Count is a comparison with zero. A found answer
        // must be returned even if the stack still has entries.
        void CheckPostGuard(int start, int stack, int table, int answer, string node, string tuple)
        {
            int error = code.FindIndex(start, x => x.Code == Ldstr);
            if (error < 0 || code.Skip(error).Take(4).ToArray() is not
                [{ Code: Ldstr }, { Code: Ldstr }, { Code: Newobj }, { Code: Throw }]) throw Bad(start);
            foreach (bool empty in new[] { true, false })
            foreach (var result in new[] { Nil, Id(1) })
            {
                var length = new Val("pending count", 0, null);
                var entry = new Path(Cond.True, new(S, _ => Nil)) { Slots = { [stack] = WorkStack, [answer] = result } };
                bool Guard(Path st, Instruction x)
                {
                    if (Store(x) == stack || Store(x) == table || Store(x) == answer || x.Code is Starg or Starg_s) throw Bad(start);
                    if (x.Code == Box && method.M.TypeName(MetadataTokens.EntityHandle(x.Operand)) == node &&
                        st.Stack.LastOrDefault()?.Width == 64) return true;
                    if (x.Code == Callvirt)
                    {
                        Framework(x, StackType + "::get_Count()Int32", tuple);
                        if (st.Pop() != WorkStack) throw Bad(start);
                        st.Stack.Add(length);
                    }
                    else if (x.Code == Cgt && st.Pop() == Scalar(0) && st.Pop() == length)
                        st.Stack.Add(Scalar(empty ? 0 : 1));
                    else if (x.Code is Ceq or Cgt_un or Beq or Beq_s or Bne_un or Bne_un_s) throw Bad(start);
                    else return false;
                    return true;
                }
                if (Run(entry, start, code.Count, null, Guard, header, innerCut: error) is not [var path] ||
                    (result != Nil ? path.Result != result : path.Result != null || path.PausedAt != (empty ? error : header)))
                    throw Bad(start);
            }
        }

        // F# uses a value option around each dictionary key. Accept only
        // the real Some constructor with the declared node as its payload.
        static bool SomeNode(Callee call, string node) =>
            FSharpMember(call) && !call.HasThis && call.TypeArgs.SequenceEqual([node]) &&
            call.Key == ValueOptionType + "::NewValueSome(!0)" + ValueOptionType + "<!0>";

        void ReadOptionalChild(PostLoop loop)
        {
            if (code is not [{ Argument: 1 }, { Code: Box } box, { Code: Brtrue or Brtrue_s } exists,
                { Code: Ldc_i4_0 }, { Code: Ret }, { Argument: 0 } map, { Argument: 1 }, { Code: ILOpCode.Call } some,
                { Code: Callvirt } get, { Code: Ret }] || exists.Target != map.Pc ||
                method.M.TypeName(MetadataTokens.EntityHandle(box.Operand)) != loop.Node ||
                !SomeNode(ResolveWork(some), loop.Node)) throw Bad(0);
            Framework(get, DictionaryMethods + "get_Item(!0)!1", loop.Key, "Int32");
        }
    }
}
