using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string RecordMarker = "Prove::PathMaximumCount(!!0,String)Int64`1";
    const string AlternatingMarker = "Prove::LongestAlternatingPath(!!0)Int64`1";
    sealed record PathFold(string? Key, int Limit) : NodeValue;

    NodeFormula? PathFoldSpec(Module m, List<Instruction> code, int pos, string node)
    {
        Callee Target(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        if (code.Skip(pos).ToArray() is not [
            { Argument: 0 }, { Code: ILOpCode.Call } size, var limit, { Code: Conv_i8 },
            { Code: Cgt }, { Code: Ldc_i4_0 }, { Code: Ceq }, { Code: ILOpCode.Call } assume,
            { Code: Newobj } create, { Argument: 0 }, { Code: ILOpCode.Call or Callvirt } call,
            { Code: Conv_i8 }, { Argument: 0 }, .., { Code: ILOpCode.Call } marker, { Code: Ceq }, { Code: Ret }] ||
            Target(size) is not { Key: TreeSizeMarker, HasThis: false, MethodArgs: [var type] } || type != node ||
            Target(marker) is not { Key: RecordMarker or AlternatingMarker, HasThis: false, MethodArgs: [var arg] } query ||
            arg != node) return null;
        var ctor = Target(create);
        if (IntLiteral(limit) is not int max || max is < 1 or > 0x7fefffff ||
            Target(assume) is not { Key: "Prove::Assume(Boolean)Void", HasThis: false } ||
            !IsCtor(ctor.RequireDefinition()) || ctor.Sig.ParameterTypes.Length != 0)
            throw BadNodeSpec();
        string? key = null;
        if (query.Key == RecordMarker)
        {
            if (code.Count != pos + 17 || code[pos + 13] is not { Code: Ldstr } field) throw BadNodeSpec();
            key = m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(field.Operand)));
        }
        else if (code.Count != pos + 16) throw BadNodeSpec();
        return new(Target(call), ctor.RequireDefinition(), new PathFold(key, max), null, KeyOperation.None);
    }

    sealed partial class LinkProgram
    {
        // The pending subtrees partition the unvisited nodes. Each frame
        // carries the path state for exactly its own root. A step consumes
        // one node and adds only its present children, in either order.
        public void VerifyPathFold(string node, int other, int? key, int limit)
        {
            const string stack = "System.Collections.Generic.Stack`1";
            bool count = key != null;
            int arity = count ? 2 : 3;
            string[] types = count ? [node, "Int32"] : [node, "Int32", "Int32"];
            string tuple = StructTuplePrefix + arity;
            string frame = tuple + "<" + string.Join(",", types) + ">";
            if (!instance || code.ToArray() is not [
                { Code: Newobj } create, { StoresLocal: true } pending, ..,
                { LoadsLocal: true } read, { Code: Callvirt } length, { Code: Ldc_i4_0 },
                { Code: Bgt or Bgt_s } back, { LoadsLocal: true } answer, { Code: Ret }] ||
                pending.Local != read.Local || pending.Local == answer.Local) throw Bad(0);
            BufferCall(create, ".ctor()Void", stack, frame);
            BufferCall(length, "get_Count()Int32", stack, frame);
            test = code.Count - 6;
            header = code.FindIndex(x => x.Pc == back.Target);
            if (header <= 2 || header + 2 >= test || code[header - 1] is not { Code: Br or Br_s } branch ||
                branch.Target != read.Pc || !code[header].LoadsLocal || code[header].Local != pending.Local ||
                code[header + 1].Code != Callvirt) throw Bad(0);
            BufferCall(code[header + 1], "Pop()!0", stack, frame);
            booleanQuery = true;
            paired = true; // Allow signed Int32 comparisons on the two path values.
            var current = Id(1);
            var work = Id(4);
            var frames = new Dictionary<Val, Val[]>();
            Val Pack(params Val[] parts)
            {
                var id = Id((ulong)frames.Count + 10);
                frames.Add(id, parts);
                return id;
            }
            static Val Word(int n) => Smt.Const(unchecked((uint)n), 32);
            Val Max(Val a, Val b) => S.Ite(S.Compare("bvsgt", a, b), a, b);
            var zero = Word(0);
            var one = Word(1);
            var value = S.Fresh("path_value", 32);
            var previous = S.Fresh("path_peak", 32);
            var leftLength = S.Fresh("left_length", 32);
            var rightLength = S.Fresh("right_length", 32);
            var total = S.Fresh("total", 32);
            Val left = Nil, right = Nil;
            bool Step(Path st, Instruction x)
            {
                int pc = code.IndexOf(x);
                if (IntLiteral(x) is int literal) st.Stack.Add(Word(literal));
                else if (x.Code is Ldloca or Ldloca_s)
                {
                    if (code[pc + 1].Code != Ldfld || !frames.ContainsKey(st.Get(x.Operand))) throw Bad(pc);
                    st.Stack.Add(st.Get(x.Operand));
                }
                else if (x.Code == Ldfld)
                {
                    var obj = st.Pop();
                    if (obj == current && pc >= header)
                        st.Stack.Add(x.Operand == link ? left : x.Operand == other ? right :
                            x.Operand == key ? value : throw Bad(pc));
                    else
                    {
                        var token = MetadataTokens.EntityHandle(x.Operand);
                        if (!frames.TryGetValue(obj, out var fields) || token.Kind != HandleKind.MemberReference) throw Bad(pc);
                        var m = method.M;
                        var member = m.R.GetMemberReference((MemberReferenceHandle)token);
                        string name = m.R.GetString(member.Name);
                        int index = name switch { "Item1" => 0, "Item2" => 1, "Item3" => 2, _ => -1 };
                        if (index < 0 || index >= arity || m.TypeName(member.Parent) != frame ||
                            member.DecodeFieldSignature(new TypeText(m), null) != "!" + index) throw Bad(pc);
                        st.Stack.Add(fields[index]);
                    }
                }
                else if (x.Code == Callvirt)
                {
                    BufferCall(x, "Push(!0)Void", stack, frame);
                    var item = st.Pop();
                    if (st.Pop() != work || !frames.ContainsKey(item)) throw Bad(pc);
                    st.Children = st.Children.Add(item);
                }
                else if (x.Code == Newobj)
                {
                    var ctor = proof.world.Resolve(method.M, MetadataTokens.EntityHandle(x.Operand));
                    proof.RequireFrameworkMember(ctor);
                    if (ctor.Key != tuple + (count ? "::.ctor(!0,!1)Void" : "::.ctor(!0,!1,!2)Void") ||
                        !ctor.TypeArgs.SequenceEqual(types)) throw Bad(pc);
                    var parts = new Val[arity];
                    for (int i = arity - 1; i >= 0; i--) parts[i] = st.Pop();
                    if (parts[0].Width != 64 || parts.Skip(1).Any(v => v.Width != 32)) throw Bad(pc);
                    st.Stack.Add(Pack(parts));
                }
                else if (x.Code is ILOpCode.Call or Add)
                {
                    var b = st.Pop();
                    var a = st.Pop();
                    if (a.Width != 32 || b.Width != 32) throw Bad(pc);
                    if (x.Code == Add)
                    {
                        var sum = S.Binary("bvadd", a, b);
                        var wide = S.Binary("bvadd", S.Resize(a, 64, true), S.Resize(b, 64, true));
                        Check(st.Guard, Eq(S.Resize(sum, 64, true), wide), pc, "path arithmetic overflow");
                        st.Stack.Add(sum);
                    }
                    else
                    {
                        var callee = proof.world.Resolve(method.M, MetadataTokens.EntityHandle(x.Operand));
                        proof.RequireFrameworkMember(callee);
                        if (callee.Key != "System.Math::Max(Int32,Int32)Int32") throw Bad(pc);
                        st.Stack.Add(Max(a, b));
                    }
                }
                else return false;
                return true;
            }

            Path Entry(Cond guard) => new(guard, new(S, _ => Nil))
            {
                Slots = new() { [pending.Local] = work }, Children = []
            };
            void Finish(Path path, Val expected, params Val[][] pushes)
            {
                if (path.PausedAt != test || path.Get(pending.Local) != work || path.Children.Length != pushes.Length)
                    throw new Unsupported("expected one pending frame per unvisited subtree");
                Check(path.Guard, Eq(path.Get(answer.Local), expected), test, "incorrect path aggregate");
                foreach (var push in pushes)
                {
                    var matches = path.Children.Select(id => frames[id]).Where(f => f[0] == push[0]).ToArray();
                    if (matches.Length != 1) throw new Unsupported("incorrect pending subtree");
                    for (int i = 1; i < arity; i++)
                        Check(path.Guard, Eq(matches[0][i], push[i]), test, "incorrect path state");
                }
            }
            foreach (var start in new[] { Nil, current })
            {
                var entry = Entry(Cond.True);
                entry.Slots[Input] = start;
                foreach (var path in Run(entry, 2, test, false, Step, cut: test, innerCut: header))
                    Finish(path, zero, start == Nil ? [] : count ? [[current, Word(int.MinValue)]] : [[current, zero, zero]]);
            }
            // Re-run short paths with concrete values for exact diagnostics.
            // Feed each actual pushed frame to the next pop. No induction
            // hypothesis is used to exhibit a wrong return.
            void Sample(bool firstLeft, bool secondLeft, int[] keys)
            {
                var entry = Entry(Cond.True);
                entry.Slots[Input] = current;
                if (Run(entry, 2, test, false, Step, cut: test, innerCut: header) is not
                    [{ Guard.K: true, Children.Length: 1 } path]) return;
                for (int i = 0; i < 3; i++)
                {
                    if (path.Children.Length != 1 || path.Get(pending.Local) != work) return;
                    var fields = frames[path.Children[0]];
                    current = fields[0];
                    if (current == Nil) return;
                    bool goLeft = i == 0 ? firstLeft : secondLeft;
                    left = i < 2 && goLeft ? Id((ulong)i + 2) : Nil;
                    right = i < 2 && !goLeft ? Id((ulong)i + 2) : Nil;
                    value = Word(keys[i]);
                    var next = Entry(Cond.True);
                    next.Slots[answer.Local] = path.Get(answer.Local);
                    next.Stack.Add(path.Children[0]);
                    if (Run(next, header + 2, test, false, Step) is not [{ Guard.K: true } after]) return;
                    path = after;
                }
                if (path.Children.Length != 0 || path.Get(pending.Local) != work) return;
                int expected = count ? 1 + (keys[1] >= keys[0] ? 1 : 0) +
                    (keys[2] >= Math.Max(keys[0], keys[1]) ? 1 : 0) : firstLeft == secondLeft ? 1 : 2;
                example = $"path {(firstLeft ? "left" : "right")} then {(secondLeft ? "left" : "right")} [{string.Join(",", keys)}]";
                Check(path.Guard, Eq(path.Get(answer.Local), Word(expected)), test, "incorrect path aggregate");
                example = null;
            }
            if (limit >= 3)
            {
                var arbitrary = value;
                foreach (bool a in new[] { false, true })
                    foreach (bool b in new[] { false, true })
                    {
                        current = Id(1);
                        Sample(a, b, a == b ? [0, 0, 0] : [7, 2, 5]);
                        if (failed) return;
                    }
                current = Id(1);
                value = arbitrary;
            }

            // At most limit - 1 nodes have been visited before a pop.
            // With a child still to push, at least two nodes remain.
            for (int mask = 0; mask < 4; mask++)
            {
                left = (mask & 1) == 0 ? Nil : Id(2);
                right = (mask & 2) == 0 ? Nil : Id(3);
                int available = limit - 1 - (left == Nil ? 0 : 1) - (right == Nil ? 0 : 1);
                if (available < 0) continue;
                var bound = Word(available);
                var guard = Le(total, bound);
                if (!count) guard = S.And(guard, S.And(Le(leftLength, bound), Le(rightLength, bound)));
                var entry = Entry(guard);
                entry.Slots[answer.Local] = total;
                entry.Stack.Add(count ? Pack(current, previous) : Pack(current, leftLength, rightLength));
                var peak = Max(value, previous);
                var expected = count ? S.Ite(S.Compare("bvsge", value, previous), S.Binary("bvadd", total, one), total)
                    : Max(Max(total, leftLength), rightLength);
                var children = new List<Val[]>();
                if (left != Nil) children.Add(count ? [left, peak] : [left, S.Binary("bvadd", rightLength, one), zero]);
                if (right != Nil) children.Add(count ? [right, peak] : [right, zero, S.Binary("bvadd", leftLength, one)]);
                foreach (var path in Run(entry, header + 2, test, false, Step))
                    Finish(path, expected, children.ToArray());
            }
            proof._bodyPaths.Add(Cond.True);
        }
    }
}
