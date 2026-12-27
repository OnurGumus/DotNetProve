using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // A pending stack denotes the concatenation of leaf sequences
        // from top to bottom. A pop either emits the single leaf or
        // replaces a subtree by its nonempty children in traversal order.
        // The sum of pending subtree sizes decreases by one in both cases.
        public void VerifyLeafCopy(string node, int other, int key, int limit)
        {
            const string stack = "System.Collections.Generic.Stack`1";
            if (instance || code.ToArray() is not [
                { Code: Newobj } create, { StoresLocal: true } output,
                { Code: Newobj } work, { StoresLocal: true } pending, ..,
                { LoadsLocal: true } read, { Code: Callvirt } count, { Code: Ldc_i4_0 },
                { Code: Bgt or Bgt_s } back, { LoadsLocal: true } load, { Code: Callvirt } result, { Code: Ret }] ||
                output.Local == pending.Local || read.Local != pending.Local || load.Local != output.Local)
                throw Bad(0);
            BufferCall(create, ".ctor()Void");
            BufferCall(work, ".ctor()Void", stack, node);
            BufferCall(count, "get_Count()Int32", stack, node);
            BufferCall(result, "ToArray()!0[]");
            header = code.FindIndex(x => x.Pc == back.Target);
            test = code.Count - 7;
            if (header <= 4 || header + 2 >= test || code[header - 1] is not { Code: Br or Br_s } jumpToTest ||
                jumpToTest.Target != read.Pc || !code[header].LoadsLocal ||
                code[header].Local != pending.Local || code[header + 1].Code != Callvirt)
                throw Bad(0);
            BufferCall(code[header + 1], "Pop()!0", stack, node);

            var list = Id(4);
            var todo = Id(5);
            var current = Id(1);
            Path Entry() => new(Cond.True, new(S, _ => Nil))
            {
                Slots = new() { [output.Local] = list, [pending.Local] = todo }, Children = []
            };
            bool Push(Path st, Instruction x)
            {
                if (x.Code != Callvirt) return false;
                BufferCall(x, "Push(!0)Void", stack, node);
                var child = st.Pop();
                if (st.Pop() != todo) throw Bad(code.IndexOf(x));
                st.Children = st.Children.Add(child);
                return true;
            }
            void CheckBuffers(Path st)
            {
                if (st.Get(output.Local) != list || st.Get(pending.Local) != todo)
                    throw new Unsupported("changed output or pending stack in a tree traversal");
            }
            foreach (var rootNode in new[] { Nil, current })
            {
                var start = Entry();
                start.Slots[Input] = rootNode;
                foreach (var path in Run(start, 4, test, false, Push, cut: test, innerCut: header))
                {
                    CheckBuffers(path);
                    if (path.PausedAt != test || !path.Children.SequenceEqual(rootNode == Nil ? [] : new[] { current }))
                        throw new Unsupported("expected only the non-null root on the initial stack");
                }
            }

            var value = S.Fresh($"leaf_value{proof._results++}", 32);
            for (int mask = 0; mask < 4; mask++)
            {
                var left = (mask & 1) == 0 ? Nil : Id(2);
                var right = (mask & 2) == 0 ? Nil : Id(3);
                var expected = new[] { right, left }.Where(child => child != Nil).ToArray();
                if (expected.Length >= limit) continue;
                var entry = Entry();
                // Pop consumes the top. No operation below can observe the
                // rest of the stack, so leave the pending suffix abstract.
                entry.Stack.Add(current);
                bool Step(Path st, Instruction x)
                {
                    if (x.Code == Ldfld)
                    {
                        if (st.Pop() != current) throw Bad(code.IndexOf(x));
                        st.Stack.Add(x.Operand == link ? left : x.Operand == other ? right :
                            x.Operand == key ? value : throw Bad(code.IndexOf(x)));
                        return true;
                    }
                    if (x.Code != Callvirt || ChildMember(x).Key != ChildList + "::Add(!0)Void") return Push(st, x);
                    BufferCall(x, "Add(!0)Void");
                    if (st.Pop() != value || st.Pop() != list || st.Written) throw Bad(code.IndexOf(x));
                    st.Written = true;
                    return true;
                }
                foreach (var path in Run(entry, header + 2, test, false, Step))
                {
                    CheckBuffers(path);
                    if (path.PausedAt != test || path.Guard.K != true) throw Bad(header);
                    if (path.Written != (mask == 0) || !path.Children.SequenceEqual(expected))
                    {
                        example = $"root with {(mask switch { 0 => "no children", 1 => "left child", 2 => "right child", _ => "two children" })}";
                        Check(path.Guard, Cond.False, test, "incorrect leaf emission or child order");
                        return;
                    }
                }
            }
            if (!Projection) proof._bodyPaths.Add(Cond.True);
        }
    }
}
