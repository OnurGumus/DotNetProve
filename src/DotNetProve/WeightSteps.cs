using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class WeightCheck
    {
        enum Phase { Edge, Answer, Fraction, Rounding }
        Phase phase;
        long budget = 300_000_000;
        sealed record Address(int Slot, bool Argument);

        // Straight-line blocks may branch forward and call local helpers.
        // A slot omitted at an induction boundary cannot be read. The
        // counter, outer arguments and live map cannot be overwritten.
        object? Execute(Block block, object?[] args, object?[] slots, int first, int end, int depth = 0)
        {
            if (depth > 8) throw Bad("nested calls");
            var stack = new object[block.Stack];
            int top = 0;
            int ip = first;
            Unsupported Error() => Bad($"{block.Method.Key} instruction {ip - 1}");
            void Push(object? value) => stack[top++] = value ?? throw Error();
            object Pop() => top > 0 ? stack[--top] : throw Error();
            int Integer() => Pop() is int n ? n : throw Error();
            while (ip < end)
            {
                if (--budget < 0) throw Bad("instruction budget");
                if ((budget & 8191) == 0) proof._solver.Budget.ThrowIfCancellationRequested();
                int at = ip++;
                var x = block.Code[at];
                if (x.Argument >= 0) { Push(args[x.Argument]); continue; }
                if (x.LoadsLocal) { Push(slots[x.Local]); continue; }
                if (x.StoresLocal) { slots[x.Local] = Pop(); continue; }
                if (IntLiteral(x) is int n) { Push(n); continue; }
                switch (x.Code)
                {
                    case Nop: case Tail: break;
                    case Ret:
                        if (end != block.Code.Count || top > 1) throw Error();
                        return top == 0 ? null : Pop();
                    case Ldarga:
                    case Ldarga_s:
                    case Ldloca:
                    case Ldloca_s:
                        if (phase != Phase.Rounding)
                            throw Error();
                        Push(new Address(x.Operand, x.Code is Ldarga or Ldarga_s)); break;
                    case Starg:
                    case Starg_s:
                        if (phase != Phase.Rounding) throw Error();
                        args[x.Operand] = Pop(); break;
                    case Initobj:
                        if (Pop() is not Address { Argument: false } loc ||
                            module.TypeName(MetadataTokens.EntityHandle(x.Operand)) != Big) throw Error();
                        slots[loc.Slot] = Symbol.Zero; break;
                    case Conv_i4: if (stack[top - 1] is not int) throw Error(); break;
                    case Conv_r8:
                        if (stack[top - 1] is int i) stack[top - 1] = (double)i;
                        else if (stack[top - 1] is not (Symbol.Up or Symbol.Down)) throw Error();
                        break;
                    case Neg: Push(checked(-Integer())); break;
                    case Add:
                    case Sub:
                    case Cgt_un:
                    case Ceq:
                        if (x.Code == Sub && top >= 2 && stack[top - 1] is Symbol.DenLength && stack[top - 2] is Symbol.NumLength)
                        { top -= 2; Push(difference); break; }
                        int b = Integer(), a = Integer();
                        Push(x.Code switch
                        {
                            Add => checked(a + b),
                            Sub => checked(a - b),
                            Cgt_un => (uint)a > (uint)b ? 1 : 0,
                            _ => a == b ? 1 : 0
                        });
                        break;
                    case Br:
                    case Br_s:
                    case Brtrue:
                    case Brtrue_s:
                    case Brfalse:
                    case Brfalse_s:
                    case Bge:
                    case Bge_s:
                    case Bgt:
                    case Bgt_s:
                    case Ble:
                    case Ble_s:
                    case Blt:
                    case Blt_s:
                        bool jump;
                        if (x.Code is Br or Br_s) jump = true;
                        else if (x.Code is Brtrue or Brtrue_s or Brfalse or Brfalse_s)
                            jump = (Integer() != 0) == (x.Code is Brtrue or Brtrue_s);
                        else
                        {
                            int r = Integer(), l = Integer();
                            jump = x.Code switch { Bge or Bge_s => l >= r, Bgt or Bgt_s => l > r, Blt or Blt_s => l < r, _ => l <= r };
                        }
                        if (!block.Targets.TryGetValue(x.Target, out int dest) || dest < ip || dest >= end) throw Error();
                        if (jump) ip = dest;
                        break;
                    case Ldelem_r8:
                        if (Pop() is not Symbol.Index || Pop() is not Symbol.Weights) throw Error();
                        Push(Symbol.Input); break;
                    case Ldelem when module.TypeName(MetadataTokens.EntityHandle(x.Operand)) == Pair:
                    case Ldelem_ref:
                        if (Pop() is not Symbol.Index || Pop() is not Symbol.Fractions) throw Error();
                        Push(Weight); break;
                    case Newobj:
                    case ILOpCode.Call:
                    case Callvirt:
                        var c = block.Calls[at];
                        int size = c.Sig.ParameterTypes.Length + (x.Code != Newobj && c.HasThis ? 1 : 0);
                        top -= size;
                        if (top < 0) throw Error();
                        var result = Apply(c, stack.AsSpan(top, size), args, slots, depth);
                        if (x.Code == Newobj || c.Sig.ReturnType != "Void") Push(result);
                        break;
                    default: throw Bad(x.Code.ToString());
                }
            }
            if (end == block.Code.Count || top != 0) throw Error();
            return null;
        }

        object? Apply(Callee call, ReadOnlySpan<object> args, object?[] parameters, object?[] locals, int depth)
        {
            if (call.Def?.M == module)
            {
                if (call.HasThis) throw Bad(call.Key);
                foreach (var arg in args) if (arg is Address) throw Bad(call.Key);
                var block = Read(call);
                if (phase == Phase.Edge && args is [Symbol.Input] && call.Sig.ReturnType == Pair)
                {
                    VerifyFraction(block);
                    return Weight;
                }
                if (phase == Phase.Answer && call.Sig.ReturnType == "Double" &&
                    args is [Part { Top: true } num, Part { Top: false } den] &&
                    num.Vertex == den.Vertex && num.Vertex.Id == 1)
                {
                    VerifyRounding(block);
                    return Symbol.Result;
                }
                var value = Execute(block, args.ToArray(), new object?[block.Locals], 0, block.Code.Count, depth + 1);
                if ((value == null) != (call.Sig.ReturnType == "Void")) throw Bad(call.Key);
                return value;
            }
            if (call.TypeArgs is [Big, Big])
            {
                return call.Key switch
                {
                    "System.Tuple`2::.ctor(!0,!1)Void" => new Ratio(args[0], args[1]),
                    "System.Tuple`2::get_Item1()!0" when args[0] is Ratio p => p.Top,
                    "System.Tuple`2::get_Item2()!1" when args[0] is Ratio p => p.Bottom,
                    _ => throw Bad(call.Key)
                };
            }
            if (call.Key == Big + "::get_One()" + Big) return Symbol.One;
            if (phase is Phase.Rounding or Phase.Fraction) return Numeric(call, args, parameters, locals);
            if (call.Key == ListInterface + "::get_Item(Int32)!0")
            {
                if (args is [Symbol.Edges, Symbol.Index] && call.TypeArgs is [NamePair]) return Symbol.Edge;
                if (args is [Symbol.Edge, int j] && call.TypeArgs is ["String"] && j is 0 or 1) return j == 0 ? left : right;
            }
            if (call.Key is "System.String::op_Equality(String,String)Boolean" or "System.String::Equals(String,String)Boolean"
                && args is [Vertex x, Vertex y]) return x == y ? 1 : 0;
            if (call.Key == Big + "::op_Multiply(" + Big + "," + Big + ")" + Big && phase == Phase.Edge)
                return new Product(args[0], args[1]);
            if (call.TypeArgs is ["String", Pair] && args is [Symbol.Table, Vertex v, ..])
            {
                if (call.Key == DictionaryType + "::ContainsKey(!0)Boolean" &&
                    (phase == Phase.Edge || v.Equals(parameters.LastOrDefault()) && depth == 0))
                    return labels.ContainsKey(v) ? 1 : 0;
                if (call.Key == DictionaryType + "::get_Item(!0)!1" && labels.TryGetValue(v, out var label) &&
                    (phase == Phase.Edge || v.Equals(parameters.LastOrDefault()) && depth == 0)) return label;
                if (call.Key == DictionaryType + "::set_Item(!0,!1)Void" && args[2] is Ratio pair && phase == Phase.Edge)
                { Write(v, pair); return null; }
            }
            throw Bad(call.Key);
        }
    }
}
