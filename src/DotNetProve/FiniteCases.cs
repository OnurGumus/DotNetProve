using System.Collections.Immutable;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // A finite spec starts with literal generators. Keep all other specs on
    // the symbolic path, including calls containing a generator in a branch.
    const string IntCases = "Prove::EachInt(Int32,Int32)Int32";
    const string TextCases = "Prove::EachString(String,Int32,Int32)String";

    bool TryFiniteSpec(MethodRef spec)
    {
        var m = spec.M;
        int address = m.R.GetMethodDefinition(spec.H).RelativeVirtualAddress;
        if (address == 0) return false;
        var il = m.Pe.GetMethodBody(address).GetILReader();
        // Inspect only the prefix. An unrelated spec may have a switch or
        // other opcodes unsupported by the finite interpreter.
        if (il.RemainingBytes < 7) return false;
        bool text = (ILOpCode)il.ReadByte() == Ldstr;
        il.Offset = text ? 5 : 0;
        for (int i = 0; i < 2; i++)
        {
            if (il.RemainingBytes == 0) return false;
            var op = (ILOpCode)il.ReadByte();
            if (op is not (>= Ldc_i4_m1 and <= Ldc_i4)) return false;
            int bytes = OperandSize(op);
            if (bytes > il.RemainingBytes) return false;
            il.Offset += bytes;
        }
        if (il.RemainingBytes < 5 || (ILOpCode)il.ReadByte() != ILOpCode.Call ||
            world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32())).Key != (text ? TextCases : IntCases)) return false;
        new FiniteCheck(this, spec, m.HasAttribute(spec.H, "NoOverflowAttribute")).Verify();
        return true;
    }

    // Complete finite model checking. Interpret metadata directly. Nothing
    // from the target is loaded or invoked in the verifier process. Every
    // resource limit aborts the proof rather than dropping an input or path.
    sealed class FiniteCheck(Proof proof, MethodRef spec, bool noOverflow)
    {
        const int MaxCases = 100_000;
        const string List = "System.Collections.Generic.List`1";
        sealed record Body(Instruction[] Code, Dictionary<int, int> Targets,
            ImmutableArray<string> Locals, int Stack, Dictionary<int, Callee> Calls);
        readonly Dictionary<MethodRef, Body> bodies = [];
        long remaining = 500_000_000;
        int allocated;
        static Unsupported Limit() => new("finite proof exceeds the input, instruction, recursion or storage limit");

        Body Read(MethodRef method)
        {
            if (bodies.TryGetValue(method, out var cached)) return cached;
            var m = method.M;
            var md = m.R.GetMethodDefinition(method.H);
            var owner = m.R.GetTypeDefinition(md.GetDeclaringType());
            if (m != spec.M || md.GetGenericParameters().Count != 0 || owner.GetGenericParameters().Count != 0 ||
                owner.GetMethods().Any(h => m.R.GetString(m.R.GetMethodDefinition(h).Name) == ".cctor") ||
                md.RelativeVirtualAddress == 0 || (md.Attributes & MethodAttributes.Virtual) != 0)
                throw new Unsupported("finite checks require direct local bodies without type initializers");
            var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
            var locals = body.LocalSignature.IsNil ? ImmutableArray<string>.Empty :
                m.R.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(new TypeText(m), null);
            if (locals.Any(t => t is "Byte" or "SByte" or "Int16" or "UInt16" or "UInt32" or "IntPtr" or "UIntPtr") ||
                body.ExceptionRegions.Length != 0 || (!locals.IsEmpty && !body.LocalVariablesInitialized) ||
                proof.Instructions(new Frame { Method = method, Il = body.GetILReader() }, false) is not { } code)
                throw new Unsupported("unsupported finite control flow in " + method.Key);
            proof.Interpreted.Add(method);
            var targets = new Dictionary<int, int>();
            var calls = new Dictionary<int, Callee>();
            for (int j = 0; j < code.Count; j++)
            {
                var x = code[j];
                targets.Add(x.Pc, j);
                if (x.Code is ILOpCode.Call or Callvirt or Newobj)
                    calls.Add(x.Pc, proof.world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)));
            }
            return bodies[method] = new(code.ToArray(), targets, locals, body.MaxStack, calls);
        }

        static string Literal(Module m, Instruction x) =>
            m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(x.Operand)));

        static IEnumerable<object> Domain(string? alphabet, int lo, int hi)
        {
            if (lo > hi) throw new Unsupported("empty finite domain");
            if (alphabet == null)
            {
                if ((long)hi - lo >= MaxCases) throw Limit();
                for (long i = lo; i <= hi; i++) yield return (int)i;
                yield break;
            }
            if (lo < 0 || alphabet.Length == 0 || alphabet.Distinct().Count() != alphabet.Length)
                throw new Unsupported("expected a nonempty alphabet of distinct characters and nonnegative lengths");
            if (hi > 64 || alphabet.Length > MaxCases) throw Limit();
            for (int length = lo; length <= hi; length++)
            {
                long count = 1;
                for (int j = 0; j < length; j++)
                    if ((count *= alphabet.Length) > MaxCases) throw Limit();
                var text = new char[length];
                for (int i = 0; i < count; i++)
                {
                    int q = i;
                    for (int j = length - 1; j >= 0; j--)
                    {
                        text[j] = alphabet[q % alphabet.Length];
                        q /= alphabet.Length;
                    }
                    yield return new string(text);
                }
            }
        }

        readonly Dictionary<int, object> inputs = [];

        public void Verify()
        {
            var body = Read(spec);
            var code = body.Code;
            var variables = new Dictionary<int, object[]>();
            int start = 0, cases = 1;
            while (start + 3 < code.Length)
            {
                int j = start;
                string? alphabet = code[j].Code == Ldstr ? Literal(spec.M, code[j++]) : null;
                if (j + 3 >= code.Length || IntLiteral(code[j++]) is not int lo || IntLiteral(code[j++]) is not int hi ||
                    code[j] is not { Code: ILOpCode.Call } call || body.Calls[call.Pc] is not { HasThis: false } marker ||
                    marker.Key != (alphabet == null ? IntCases : TextCases)) break;
                var values = Domain(alphabet, lo, hi).Take(MaxCases / cases + 1).ToArray();
                if (values.Length > MaxCases / cases || variables.Count >= 8) throw Limit();
                variables.Add(call.Pc, values);
                cases *= values.Length;
                // The optimizer may keep one or more inputs on the stack.
                // Execute stores normally, substituting only generator calls.
                start = j + (code[j + 1].StoresLocal ? 2 : 1);
            }
            if (variables.Count == 0 || start >= code.Length || code.Any(x => x.Code.IsBranch() && x.Target < code[start].Pc))
                throw new Unsupported("finite domains must be literal and unconditional at method entry");
            proof._bodyPaths.Add(Cond.True);
            for (int index = 0; index < cases; index++)
            {
                proof._solver.Budget.ThrowIfCancellationRequested();
                int q = index;
                foreach (var (pc, values) in variables)
                {
                    inputs[pc] = values[q % values.Length];
                    q /= values.Length;
                }
                allocated = 0;
                string? failure;
                try
                {
                    if (Eval(spec, [], 0) is not int result) throw new Unsupported("expected a finite Boolean");
                    if (result == 1) continue;
                    failure = "returns false";
                }
                catch (Exception ex) when (ex is IndexOutOfRangeException or ArgumentOutOfRangeException or ArithmeticException)
                { failure = ex.GetType().Name; }
                var witness = string.Join(", ", variables.Keys.Select(pc => System.Text.Json.JsonSerializer.Serialize(inputs[pc])));
                proof.Oblige(new State { Path = Cond.True, Stack = [], Mem = ImmutableDictionary<int, string>.Empty },
                    Cond.False, $"finite case ({witness}) {failure}", spec, code[start].Pc);
                return;
            }
        }

        void Reserve(int size)
        {
            if (size < 0 || size > 1_000_000 - allocated) throw Limit();
            allocated += size;
        }

        sealed record Receiver(string Type);
        sealed record Slice(int[] Storage);
        static int Number(object? o) => o is int x ? x : throw new Unsupported("expected a finite integer");
        static object ReadAt(object? source, int index) => source switch
        {
            int[] a => a[index],
            char[] a => (int)a[index],
            string s => (int)s[index],
            List<object> a => a[index],
            _ => throw new Unsupported("unsupported finite indexed read")
        };

        object? Eval(MethodRef method, object?[] args, int depth)
        {
            if (depth > 64) throw Limit();
            var body = Read(method);
            var locals = new object?[body.Locals.Length];
            for (int j = 0; j < locals.Length; j++)
                if (body.Locals[j] is "Int32" or "Boolean" or "Char") locals[j] = 0;
            var stack = new object?[body.Stack];
            int top = 0;
            object? PopValue() => top > 0 ? stack[--top] : throw new Unsupported("empty finite evaluation stack");
            int PopNumber() => Number(PopValue());
            void Push(object? v) => stack[top++] = v;
            for (int ip = 0; ip < body.Code.Length;)
            {
                if (--remaining < 0) throw Limit();
                if ((remaining & 4095) == 0) proof._solver.Budget.ThrowIfCancellationRequested();
                var x = body.Code[ip++];
                if (x.Argument >= 0) { Push(args[x.Argument]); continue; }
                if (x.LoadsLocal) { Push(locals[x.Local]); continue; }
                if (x.StoresLocal) { locals[x.Local] = PopValue(); continue; }
                if (IntLiteral(x) is int literal) { Push(literal); continue; }
                switch (x.Code)
                {
                    case Nop: case Tail: case Conv_i4: break;
                    case Ldstr: Push(Literal(method.M, x)); break;
                    case Dup: Push(stack[top - 1]); break;
                    case Pop: PopValue(); break;
                    case Conv_u2:
                        int u = PopNumber();
                        Push(noOverflow ? checked((int)(ushort)u) : (int)(ushort)u);
                        break;
                    case Br: case Br_s: ip = body.Targets[x.Target]; break;
                    case Brtrue:
                    case Brtrue_s:
                    case Brfalse:
                    case Brfalse_s:
                        if ((PopNumber() != 0) == (x.Code is Brtrue or Brtrue_s)) ip = body.Targets[x.Target];
                        break;
                    case Beq:
                    case Beq_s:
                    case Bne_un:
                    case Bne_un_s:
                    case Bge:
                    case Bge_s:
                    case Bgt:
                    case Bgt_s:
                    case Ble:
                    case Ble_s:
                    case Blt:
                    case Blt_s:
                        int r = PopNumber(), l = PopNumber();
                        if (x.Code switch
                        {
                            Beq or Beq_s => l == r,
                            Bne_un or Bne_un_s => l != r,
                            Bge or Bge_s => l >= r,
                            Bgt or Bgt_s => l > r,
                            Ble or Ble_s => l <= r,
                            _ => l < r
                        }) ip = body.Targets[x.Target];
                        break;
                    case Add:
                    case Sub:
                    case Mul:
                    case Div:
                    case Rem:
                    case And:
                    case Or:
                    case Xor:
                    case Ceq:
                    case Cgt:
                    case Cgt_un:
                    case Clt:
                    case Shl:
                        int b = PopNumber(), a = PopNumber();
                        Push(x.Code switch
                        {
                            Add => noOverflow ? checked(a + b) : a + b,
                            Sub => noOverflow ? checked(a - b) : a - b,
                            Mul => noOverflow ? checked(a * b) : a * b,
                            Div => a / b,
                            Rem => a % b,
                            And => a & b,
                            Or => a | b,
                            Xor => a ^ b,
                            Shl when (uint)b < 32 => a << b,
                            Ceq => a == b ? 1 : 0,
                            Cgt => a > b ? 1 : 0,
                            Cgt_un => (uint)a > (uint)b ? 1 : 0,
                            Clt => a < b ? 1 : 0,
                            _ => throw new Unsupported("unsupported finite shift")
                        });
                        break;
                    case Newarr:
                        int n = PopNumber();
                        Reserve(n);
                        Push(Allocate(method.M.TypeName(MetadataTokens.EntityHandle(x.Operand)), n));
                        break;
                    case Ldlen:
                        if (PopValue() is not Array array) throw new Unsupported("expected a finite array");
                        Push(array.Length); break;
                    case Ldelem_u1:
                    case Ldelem_u2:
                    case Ldelem_i4:
                        int i = PopNumber();
                        Push(ReadAt(PopValue(), i));
                        break;
                    case Stelem_i1:
                    case Stelem_i2:
                    case Stelem_i4:
                        int value = PopNumber(), at = PopNumber();
                        var destination = PopValue();
                        if (destination is int[] numbers) numbers[at] = x.Code switch
                        {
                            Stelem_i1 when value is 0 or 1 => value,
                            Stelem_i4 => value,
                            _ => throw new Unsupported("unsupported finite element store")
                        };
                        else if (destination is char[] chars && x.Code == Stelem_i2)
                            chars[at] = noOverflow ? checked((char)value) : (char)value;
                        else throw new Unsupported("unsupported finite element store");
                        break;
                    case Ldloca:
                    case Ldloca_s:
                        if (locals[x.Operand] is not Slice slice || body.Code[ip].Code != ILOpCode.Call ||
                            body.Calls[body.Code[ip].Pc].Key != "System.Span`1::ToArray()!0[]")
                            throw new Unsupported("unsupported finite reference");
                        Push(slice);
                        break;
                    case ILOpCode.Call:
                    case Callvirt:
                    case Newobj:
                        var target = body.Calls[x.Pc];
                        int size = target.Sig.ParameterTypes.Length + (target.HasThis && x.Code != Newobj ? 1 : 0);
                        if (top < size) throw new Unsupported("incomplete finite call arguments");
                        top -= size;
                        if (target.Key is IntCases or TextCases)
                        {
                            if (depth != 0 || !inputs.TryGetValue(x.Pc, out var input))
                                throw new Unsupported("finite inputs must be declared together at method entry");
                            Push(input);
                            break;
                        }
                        var result = Invoke(target, x.Code == Newobj, stack.AsSpan(top, size), depth);
                        if (x.Code == Newobj || target.Sig.ReturnType != "Void") Push(result);
                        break;
                    case Ret: return top == 0 ? null : PopValue();
                    default: throw new Unsupported($"finite IL {x.Code} at {method.Key} IL_{x.Pc:x4}");
                }
            }
            throw new Unsupported("unterminated finite method");
        }

        static object Allocate(string type, int size) => type switch
        {
            "System.Int32" or "System.Boolean" or "Int32" or "Boolean" => new int[size],
            "System.Char" or "Char" => new char[size],
            _ => throw new Unsupported("unsupported finite array type " + type)
        };

        readonly HashSet<Callee> validated = [];
        object? Invoke(Callee call, bool create, ReadOnlySpan<object?> args, int depth)
        {
            if (call.Def is { } fn && fn.M == spec.M)
            {
                if (validated.Add(call))
                {
                    if (call.Sig.ParameterTypes.Append(call.Sig.ReturnType).Any(t =>
                        t is "Byte" or "SByte" or "Int16" or "UInt16" or "UInt32" or "IntPtr" or "UIntPtr") ||
                        !proof.FoldMethod(call) || proof.Contracts(fn).Has || proof.MakesCheckedObject(fn))
                        throw new Unsupported("unsupported finite helper " + call.Key);
                    if (IsCtor(fn))
                    {
                        if (call.Sig.ParameterTypes.Length != 0) throw new Unsupported("expected an empty constructor");
                        proof.RequireEmptyConstructor(fn);
                    }
                }
                if (IsCtor(fn) && create)
                {
                    Reserve(1);
                    return new Receiver(DeclaringType(fn));
                }
                if (create || call.HasThis && (args[0] is not Receiver self || self.Type != DeclaringType(fn)))
                    throw new Unsupported("expected exact receiver type in a finite spec");
                return Eval(fn, args.ToArray(), depth + 1);
            }
            if (FSharpMember(call) && call is
                {
                    Key: "Microsoft.FSharp.Collections.ArrayModule::ZeroCreate(Int32)!!0[]`1",
                    MethodArgs: [var element]
                })
            {
                Reserve(Number(args[0]));
                return Allocate(element, Number(args[0]));
            }
            if (validated.Add(call)) proof.RequireFrameworkMember(call);
            switch (call.Key)
            {
                case List + "::.ctor()Void" when create: Reserve(1); return new List<object>();
                case List + "::Add(!0)Void" when args[0] is List<object> list:
                    Reserve(1); list.Add(args[1]!); return null;
                case List + "::get_Count()Int32":
                case CollectionInterface + "::get_Count()Int32":
                    return args[0] switch
                    {
                        List<object> items => items.Count,
                        Array a => a.Length,
                        _ => throw new Unsupported("expected a finite collection")
                    };
                case List + "::get_Item(Int32)!0":
                case ListInterface + "::get_Item(Int32)!0":
                case "System.String::get_Chars(Int32)Char":
                    return ReadAt(args[0], Number(args[1]));
                case "System.String::get_Length()Int32" when args[0] is string text: return text.Length;
                case "System.String::.ctor(Char[])Void" when create && args[0] is char[] chars:
                    Reserve(chars.Length); return new string(chars);
                case ArrayAsSpanFull when args[0] is int[] numbers && call.MethodArgs is ["Int32"]:
                    return new Slice(numbers);
                case "System.Span`1::ToArray()!0[]" when args[0] is Slice slice && call.TypeArgs is ["Int32"]:
                    Reserve(slice.Storage.Length); return slice.Storage.Clone();
                default: throw new Unsupported("unsupported finite call " + call.Key);
            }
        }
    }
}
