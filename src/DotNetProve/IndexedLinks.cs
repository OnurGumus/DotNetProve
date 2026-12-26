using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // Project the heap onto one array slot per parent. Every array
        // access in a step must have the same index expression. The caller
        // checks index bounds and injectivity over the full alphabet.
        public (int Offset, bool Replaces) IndexedStep(int start, int end, int cursor,
            HashSet<int> reserved, bool insert, MethodRef constructor)
        {
            Val parent = Id(1), existing = Id(2), fresh = Id(3);
            Val character = new("character", 0, null), index = new("index", 0, null);
            Val array = new("children", 0, null), address = new("address", 0, null);
            int? offset = null;
            bool allocated = false;
            var m = method.M;
            Unsupported Invalid() => new Unsupported("unsupported indexed link in " + method.Key);

            bool Indexed(Path st, Instruction x)
            {
                if (x.Argument >= 0 || Store(x) is int slot && (slot == Input || slot != cursor && reserved.Contains(slot)))
                    throw Invalid();
                if (IntLiteral(x) is >= 0 and <= 65535 and int literal)
                {
                    st.Stack.Add(Smt.Const((uint)literal, 32));
                    return true;
                }
                switch (x.Code)
                {
                    case Nop:
                    case Conv_i4 when st.Stack.Count > 0 && (st.Stack[^1] == character || st.Stack[^1].Width == 32):
                        break;
                    case Sub or Sub_ovf:
                        if (st.Pop() is not { Width: 32, K: ulong lower } || st.Pop() != character ||
                            (offset ??= (int)lower) != (int)lower) throw Invalid();
                        st.Stack.Add(index);
                        break;
                    case Ldfld when x.Operand == link && st.Pop() == parent:
                        st.Stack.Add(array);
                        break;
                    case Ldelema when m.TypeName(MetadataTokens.EntityHandle(x.Operand)) == DeclaringType(constructor):
                    case Ldelem when m.TypeName(MetadataTokens.EntityHandle(x.Operand)) == DeclaringType(constructor):
                    case Ldelem_ref:
                        if (st.Pop() != index || st.Pop() != array) throw Invalid();
                        st.Stack.Add(x.Code == Ldelema ? address : st.Heap.Read(parent));
                        break;
                    case Ldind_ref when st.Pop() == address:
                        st.Stack.Add(st.Heap.Read(parent));
                        break;
                    case Newobj when insert && !allocated &&
                        proof.world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)).Def == constructor:
                        allocated = true;
                        st.Stack.Add(fresh);
                        break;
                    case Stelem when insert && m.TypeName(MetadataTokens.EntityHandle(x.Operand)) == DeclaringType(constructor):
                    case Stelem_ref or Stind_ref when insert:
                        var child = st.Pop();
                        if (child.Width != 64 ||
                            (x.Code == Stind_ref ? st.Pop() != address : st.Pop() != index || st.Pop() != array))
                            throw Invalid();
                        st.Heap = st.Heap.Write(parent, child);
                        break;
                    default: return false;
                }
                return true;
            }

            bool replaces = false;
            foreach (bool present in new[] { false, true })
            {
                allocated = false;
                var entry = new Path(Cond.True, new(S, _ => present ? existing : Nil))
                {
                    Slots = new() { [cursor] = parent }, Stack = [character]
                };
                if (Run(entry, start, end, null, Indexed) is not [var after]) throw Invalid();
                if (!insert && !present)
                {
                    if (after.Result != Nil) throw Invalid();
                    continue;
                }
                var selected = after.Heap.Read(parent);
                if (after.Result != null || selected != existing && selected != fresh || after.Get(cursor) != selected)
                    throw Invalid();
                if (present) replaces = selected == fresh;
            }
            return (offset ?? throw Invalid(), replaces);
        }

        // The lookup was checked separately. Interpret the remaining IL
        // with its actual result and a Boolean field on the returned node.
        public bool ObserveFlag(int start, bool found, bool flag)
        {
            Val Bool(bool b) => Smt.Const(b ? 1UL : 0, 32);
            var entry = new Path(Cond.True, new(S, _ => Bool(flag))) { Stack = [found ? Id(1) : Nil] };
            bool Observe(Path st, Instruction x)
            {
                if (x.Argument >= 0 || Store(x) == Input) throw Bad(start);
                switch (x.Code)
                {
                    case Ldfld when x.Operand == link && st.Pop() == Id(1):
                        st.Stack.Add(st.Heap.Read(Id(1)));
                        break;
                    case Ldc_i4_0 or Ldc_i4_1: st.Stack.Add(Bool(x.Code == Ldc_i4_1)); break;
                    case Cgt_un when st.Pop() == Nil: st.Stack.Add(Bool(st.Pop() != Nil)); break;
                    case Ceq: st.Stack.Add(Bool(st.Pop() == st.Pop())); break;
                    default: return false;
                }
                return true;
            }
            if (Run(entry, start, code.Count, true, Observe) is not [{ Result: { Width: 32, K: 0 or 1 } value }])
                throw Bad(start);
            return value.K == 1;
        }
    }
}
