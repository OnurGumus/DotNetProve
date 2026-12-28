using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // The integer state is inferred by execution. No bits or sentinel
        // values are reserved for particular meanings.
        bool PostScalar(Path path, Instruction op)
        {
            // Identities have no ordering. Only scalar state may take
            // part in signed relational branches.
            if (op.Code is Bgt or Bgt_s or Bge or Bge_s or Blt or Blt_s or Ble or Ble_s &&
                path.Stack.TakeLast(2).Any(v => v.Width != 32)) throw Bad(code.IndexOf(op));
            if (IntLiteral(op) is int literal) path.Stack.Add(Scalar(literal));
            else if (op.Code is Or or And or Xor or Add or Add_ovf or Sub or Sub_ovf or Cgt_un)
            {
                var b = path.Pop();
                var a = path.Pop();
                if (a is not { Width: 32, K: { } x } || b is not { Width: 32, K: { } y }) throw Bad(code.IndexOf(op));
                long left = (int)x, right = (int)y;
                long value = op.Code switch
                {
                    Or => left | right, And => left & right, Xor => left ^ right,
                    Add or Add_ovf => left + right, Sub or Sub_ovf => left - right,
                    _ => x > y ? 1 : 0
                };
                if (value is < int.MinValue or > int.MaxValue) throw new Unsupported("postorder state may overflow");
                path.Stack.Add(Scalar((int)value));
            }
            else return false;
            return true;
        }

        Val PostHelper(Val[] args)
        {
            treeQuery = booleanQuery = true;
            var entry = new Path(Cond.True, new(S, _ => Nil));
            for (int i = 0; i < args.Length; i++) entry.Slots[Input - i] = args[i];
            return Run(entry, 0, code.Count, true, PostScalar) is [{ Result: { Width: 32, K: not null } value }]
                ? value : throw Bad(0);
        }

        sealed record PostStep(Val Left, Val Right, Val P, Val Q, int LeftState, int RightState);

        Path PostEvent(PostLoop loop, PostStep step, bool ready)
        {
            var current = Id(1);
            var entry = new Path(Cond.True, new(S, _ => Nil))
            {
                Slots = { [loop.Table] = MapArg, [loop.Stack] = WorkStack, [Second] = step.P, [Third] = step.Q,
                    [loop.Item] = Work(current, [Scalar(ready ? 1 : 0)]) }
            };
            if (loop.Answer >= 0) entry.Slots[loop.Answer] = Nil;
            Val Child(Val id)
            {
                if (!ready || id == Nil && loop.Answer < 0) throw Bad(loop.Start);
                return id == Nil ? Scalar(0) : id == step.Left ? Scalar(step.LeftState) :
                    id == step.Right ? Scalar(step.RightState) : throw Bad(loop.Start);
            }
            bool Execute(Path path, Instruction x)
            {
                int at = code.IndexOf(x);
                if (at < loop.Start || x.Code is Starg or Starg_s || Store(x) == loop.Stack || Store(x) == loop.Table)
                    throw Bad(at);
                if (PostScalar(path, x)) return true;
                if (x.Code == Box && method.M.TypeName(MetadataTokens.EntityHandle(x.Operand)) == loop.Node &&
                    path.Stack.LastOrDefault()?.Width == 64) return true;
                if (x.Code == Ldfld)
                {
                    var owner = path.Pop();
                    if (owner.Items != null && loop.Answer < 0)
                    {
                        string name = FieldName(method.M, x.Operand);
                        path.Stack.Add(Parts(owner)[name == loop.Tuple + "::Item1" ? 0 :
                            name == loop.Tuple + "::Item2" ? 1 : throw Bad(at)]);
                    }
                    else if (owner == current)
                        path.Stack.Add(x.Operand == link ? step.Left : x.Operand == rightLink ? step.Right : throw Bad(at));
                    else throw Bad(at);
                }
                else if (x.Code == Newobj)
                {
                    Framework(x, TupleInit(OpenName(loop.Tuple), 2), loop.Node, "Boolean");
                    var flag = path.Pop();
                    var id = path.Pop();
                    if (flag is not { Width: 32, K: 0 or 1 } || id.Width != 64) throw Bad(at);
                    path.Stack.Add(Work(id, [flag]));
                }
                else if (x.Code == Callvirt)
                {
                    var call = ResolveWork(x);
                    if (call.Key == StackType + "::Push(!0)Void")
                    {
                        Framework(x, call.Key, loop.Tuple);
                        var item = path.Pop();
                        if (path.Pop() != WorkStack || item.Items == null) throw Bad(at);
                        path.Pending = path.Pending.Push(item);
                    }
                    else if (call.Key == DictionaryMethods + "get_Item(!0)!1" && loop.Answer < 0)
                    {
                        Framework(x, call.Key, loop.Key, "Int32");
                        var id = path.Pop();
                        if (path.Pop() != MapArg) throw Bad(at);
                        path.Stack.Add(Child(id));
                    }
                    else
                    {
                        Framework(x, DictionaryMethods + "set_Item(!0,!1)Void", loop.Key, "Int32");
                        var value = path.Pop();
                        var key = path.Pop();
                        if (loop.Answer >= 0)
                            key = Parts(key) is [var wrapped] ? wrapped : throw Bad(at);
                        if (!ready || key != current || path.Pop() != MapArg || path.Cut != null ||
                            value is not { Width: 32, K: not null }) throw Bad(at);
                        path.Cut = value;
                    }
                }
                else if (x.Code == ILOpCode.Call)
                {
                    var call = ResolveWork(x);
                    if (loop.Answer >= 0 && TupleItem(call) is >= 0 and var index)
                    {
                        Framework(x, OpenName(loop.Tuple) + $"::get_Item{index + 1}()!{index}", loop.Node, "Boolean");
                        path.Stack.Add(Parts(path.Pop())[index]);
                    }
                    else if (GenericEqualityOn(call, loop.Node))
                        path.Stack.Add(S.FromCond(Eq(path.Pop(), path.Pop())));
                    else if (loop.Answer >= 0 && SomeNode(call, loop.Node)) path.Stack.Add(Work(path.Pop(), []));
                    else if (loop.Answer >= 0 && call.Sig.ParameterTypes is [_, var arg] && arg == loop.Node)
                    {
                        var fn = SequenceHelper(x, "Int32", DictionaryType + "<" + loop.Key + ",Int32>", loop.Node);
                        fn.ReadOptionalChild(loop);
                        var id = path.Pop();
                        if (path.Pop() != MapArg) throw Bad(at);
                        path.Stack.Add(Child(id));
                    }
                    else
                    {
                        var types = call.Sig.ParameterTypes.ToArray();
                        if (types.Length is < 1 or > 3 || types.Any(t => t is not ("Int32" or "Boolean"))) throw Bad(at);
                        var args = new Val[types.Length];
                        for (int j = args.Length - 1; j >= 0; j--)
                        {
                            args[j] = path.Pop();
                            if (args[j].Width != 32 || types[j] == "Boolean" && args[j].K is not (0 or 1)) throw Bad(at);
                        }
                        path.Stack.Add(SequenceHelper(x, "Int32", types).PostHelper(args));
                    }
                }
                else return false;
                return true;
            }
            if (Run(entry, loop.Start, loop.End, null, Execute) is not [{ Guard.K: true } result]) throw Bad(loop.Start);
            if (loop.Answer >= 0)
            {
                if (result.Result != null) throw Bad(loop.Start);
                var answer = result.Get(loop.Answer);
                if (answer != Nil) result.Result = answer;
            }
            return result;
        }
    }
}
