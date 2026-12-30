using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        LinkProgram SequenceHelper(Instruction op, string result, params string[] args)
        {
            var call = ResolveWork(op);
            if (call.HasThis || !proof.FoldMethod(call) || call.Def is not { } fn || fn.M != method.M ||
                call.Sig.ReturnType != result || !args.SequenceEqual(call.Sig.ParameterTypes)) throw Bad(code.IndexOf(op));
            return new(proof, fn, proof.NodeBody(fn), link, false);
        }

        public void VerifyTreeSequences(TreeSequences spec, int other, int key, string node, bool pair)
        {
            if (proof.nativeWidth == 16 || (ulong)spec.Limit > MaxArrayLength ||
                proof.nativeWidth == 32 && (ulong)spec.Limit > StorageLimits.GrowthCount(4, MaxArrayLength))
                throw new Unsupported("cannot bound traversal storage");
            VerifySize(spec.Size, other, node);
            treeQuery = booleanQuery = true;
            var reader = this;
            LinkProgram? comparator = null;
            if (pair)
            {
                if (code is not [var a, { Code: ILOpCode.Call } readA, var b, { Code: ILOpCode.Call } readB,
                    { Code: ILOpCode.Call } compare, { Code: Ret }] || Load(a) != Input || Load(b) != Second ||
                    readA.Operand != readB.Operand) throw Bad(0);
                if (!proof.IntSequenceEqual(ResolveWork(compare)))
                    comparator = SequenceHelper(compare, "Boolean", "Int32[]", "Int32[]");
                reader = SequenceHelper(readA, "Int32[]", node);
            }
            var words = reader.ReadWords(node, other, key);
            proof._bodyPaths.Add(Cond.True);

            // A word denotes a concatenation of the current key and entire
            // child traversals. Each child is smaller and occurs once. This
            // also bounds the output and the pending stack by the node count.
            Token[] Expected(int shape)
            {
                var result = new List<Token>();
                if (!spec.Leaves || shape == 0) result.Add(Token.Key);
                if ((shape & 1) != 0) result.Add(Token.Left);
                if ((shape & 2) != 0) result.Add(Token.Right);
                return result.ToArray();
            }
            bool correct = Enumerable.Range(0, 4).All(i => words[i].SequenceEqual(Expected(i)));
            comparator?.VerifySequenceEqual(spec.Limit, replay: !correct);
            if (correct) return;

            // An incorrect projection need not change equality (for example
            // reversing both sequences). Only report a real pair of inputs.
            int[] Expand(SampleTree? t, bool actual)
            {
                if (t == null) return [];
                int shape = (t.Left == null ? 0 : 1) + (t.Right == null ? 0 : 2);
                var result = new List<int>();
                foreach (var part in actual ? words[shape] : Expected(shape))
                    if (part == Token.Key) result.Add(t.Value);
                    else result.AddRange(Expand(part == Token.Left ? t.Left : t.Right, actual));
                if (result.Count > spec.Limit) throw new Unsupported("unbounded traversal replay");
                return result.ToArray();
            }
            var trees = new List<SampleTree> { new(0), new(1) };
            if (spec.Limit >= 2) trees.AddRange([new(1, new(0)), new(1, null, new(0))]);
            if (spec.Limit >= 3) trees.AddRange([new(1, new(0), new(1)), new(1, new(0), new(0))]);
            if (spec.Limit >= 5) trees.AddRange([new(0, new(1, new(0), new(1)), new(0)),
                new(1, new(0), new(0, new(1), new(0)))]);
            static string Show(SampleTree? t) => t == null ? "_" : $"{t.Value},{Show(t.Left)},{Show(t.Right)}";
            foreach (var x in trees)
            {
                if (!pair && !Expand(x, true).SequenceEqual(Expand(x, false)))
                {
                    example = $"preorder [{Show(x)}]";
                    Check(Cond.True, Cond.False, code.Count - 1, "wrong traversal values");
                    return;
                }
                if (!pair) continue;
                foreach (var y in trees)
                    if (Expand(x, true).SequenceEqual(Expand(y, true)) != Expand(x, false).SequenceEqual(Expand(y, false)))
                    {
                        example = $"preorder [{Show(x)}] and [{Show(y)}]";
                        Check(Cond.True, Cond.False, 4, "wrong sequence comparison");
                        return;
                    }
            }
            throw new Unsupported("cannot establish traversal order");
        }

        enum Token { Null, Root, Left, Right, Key, Output, Work, Zero, One }

        // Check the fresh buffers, the initial work item and the only exit.
        // For a recursive visitor the null case must leave the output alone.
        Token[][] ReadWords(string node, int other, int key)
        {
            if (code is not [{ Code: Newobj } list, { StoresLocal: true } save, .., { LoadsLocal: true } load,
                { Code: Callvirt } copy, { Code: Ret }] || save.Local != load.Local) throw Bad(0);
            Framework(list, ListMethods + ".ctor()Void", "Int32");
            Framework(copy, ListMethods + "ToArray()!0[]", "Int32");
            int output = save.Local;
            if (code is [_, _, { Code: Newobj } stack, { StoresLocal: true } work, { LoadsLocal: true } init,
                var rootArg, { Code: Callvirt } push, { LoadsLocal: true } guard, { Code: Ldloca or Ldloca_s } item,
                { Code: Callvirt } pop, { Code: Brfalse or Brfalse_s } empty, .., _, _, _])
            {
                Framework(stack, StackType + "::.ctor()Void", node);
                Framework(push, StackType + "::Push(!0)Void", node);
                Framework(pop, TryPop, node);
                if (Load(rootArg) != Input || work.Local != init.Local || work.Local != guard.Local || output == work.Local ||
                    item.Operand == output || item.Operand == work.Local || empty.Target != load.Pc) throw Bad(0);
                return Enumerable.Range(0, 4).Select(shape => ReadWord(node, other, key, shape,
                    new() { [item.Operand] = Token.Root, [output] = Token.Output, [work.Local] = Token.Work },
                    11, 7)).ToArray();
            }
            int i = 2;
            if (code is [_, _, { LoadsLocal: true } from, { StoresLocal: true }, ..] && from.Local == output) i += 2;
            if (code.Count != i + 6 || !code[i].LoadsLocal || code[i].Local != output || Load(code[i + 1]) != Input ||
                code[i + 2].Code != ILOpCode.Call) throw Bad(0);
            var visitor = SequenceHelper(code[i + 2], "Void", ListPrefix + "Int32>", node);
            Token[] Visit(int shape) => visitor.ReadWord(node, other, key, shape,
                new() { [Input] = Token.Output, [Second] = shape < 0 ? Token.Null : Token.Root }, 0, 0);
            if (Visit(-1).Length != 0) throw Bad(0);
            return Enumerable.Range(0, 4).Select(Visit).ToArray();
        }

        // Only child presence can affect control flow. The key is opaque,
        // so these cases cover every integer, including duplicates.
        Token[] ReadWord(string node, int other, int key, int shape, Dictionary<int, Token> slots, int start, int again)
        {
            bool visit = start == 0;
            treeQuery = true;
            var operands = new Stack<Token>();
            var word = new List<Token>();
            var work = new Stack<Token>();
            int i = start;
            Token Pop() => operands.TryPop(out var value) ? value : throw Bad(i);
            Token Get(int slot) => slots.TryGetValue(slot, out var value) ? value : throw Bad(i);
            void Child(Token output, Token child)
            {
                if (shape < 0 || output != Token.Output || child is not (Token.Left or Token.Right or Token.Null))
                    throw Bad(i);
                if (child != Token.Null) word.Add(child);
            }
            while (true)
            {
                if (i >= (visit ? code.Count : code.Count - 3)) throw Bad(start);
                var op = code[i];
                if (Load(op) is int slot) operands.Push(Get(slot));
                else if (Store(op) is int dest)
                {
                    if (!visit && slots.GetValueOrDefault(dest) is Token.Work or Token.Output) throw Bad(i);
                    slots[dest] = Pop();
                }
                else if (op.Code == Nop) { }
                else if (op.Code == Box && method.M.TypeName(MetadataTokens.EntityHandle(op.Operand)) == node &&
                    operands.TryPeek(out var boxed) && boxed is Token.Root or Token.Null or Token.Left or Token.Right) { }
                else if (op.Code == Ldc_i4_0) operands.Push(Token.Zero);
                else if (op.Code == Ldc_i4_1) operands.Push(Token.One);
                else if (op.Code == Ldfld && Pop() == Token.Root)
                    operands.Push(op.Operand == key ? Token.Key :
                        op.Operand == link ? ((shape & 1) == 0 ? Token.Null : Token.Left) :
                        op.Operand == other ? ((shape & 2) == 0 ? Token.Null : Token.Right) : throw Bad(i));
                else if (op.Code == Callvirt)
                {
                    var arg = Pop();
                    var receiver = Pop();
                    if (!visit && receiver == Token.Work && arg is Token.Left or Token.Right)
                    {
                        Framework(op, StackType + "::Push(!0)Void", node);
                        work.Push(arg);
                    }
                    else
                    {
                        if (receiver != Token.Output || arg != Token.Key) throw Bad(i);
                        Framework(op, ListMethods + "Add(!0)Void", "Int32");
                        word.Add(arg);
                    }
                }
                else if (visit && op.Code == ILOpCode.Call && SelfCall(op))
                {
                    var child = Pop();
                    Child(Pop(), child);
                }
                else if (visit && op.Code == Ret) break;
                else if (op.Code is Br or Br_s or Brtrue or Brtrue_s or Brfalse or Brfalse_s)
                {
                    if (op.Code is not (Br or Br_s))
                    {
                        var test = Pop();
                        if (test is Token.Key or Token.Output or Token.Work) throw Bad(i);
                        if ((test is Token.Null or Token.Zero) != (op.Code is Brfalse or Brfalse_s)) { i++; continue; }
                    }
                    if (op.Target == code[again].Pc)
                    {
                        if (visit) Child(Get(Input), Get(Second));
                        break;
                    }
                    int next = code.FindIndex(x => x.Pc == op.Target);
                    if (next <= i) throw Bad(i);
                    i = next;
                    continue;
                }
                else throw Bad(i);
                i++;
            }
            if (operands.Count != 0) throw Bad(i);
            return [.. word, .. work];
        }
    }
}
