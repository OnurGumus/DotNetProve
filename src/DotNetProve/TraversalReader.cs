using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    MethodRef StatelessReceiver(Callee create, Callee call, ImmutableArray<string> parameters, string result)
    {
        if (create is not { Def: { } ctor, HasThis: true, TypeArgs: [], MethodArgs: [] } ||
            !IsCtor(ctor) || !create.Sig.ParameterTypes.IsEmpty ||
            call is not { HasThis: true, Def: { } method, TypeArgs: [], MethodArgs: [] } ||
            !call.Sig.ParameterTypes.SequenceEqual(parameters) || call.Sig.ReturnType != result ||
            ctor.M != method.M || DeclaringType(ctor) != DeclaringType(method))
            throw new Unsupported("expected a query on a fresh stateless receiver");
        RequireEmptyConstructor(ctor);
        var m = method.M;
        var type = m.R.GetTypeDefinition(m.R.GetMethodDefinition(method.H).GetDeclaringType());
        if (type.BaseType.IsNil || m.TypeName(type.BaseType) != "System.Object" ||
            type.GetFields().Count != 0 || type.GetGenericParameters().Count != 0 ||
            type.GetMethods().Any(h => m.R.GetString(m.R.GetMethodDefinition(h).Name) == ".cctor"))
            throw new Unsupported("state or initialization on the traversal receiver");
        Interpreted.Add(method);
        return method;
    }

    // Shared by the optimized graph, grid and binary tree rules. Readers
    // consume the entire body, bind distinct live locals and check both
    // ends of every branch before applying an induction summary.
    sealed partial class TraversalReader(Proof proof, Frame frame, List<Instruction> code, int input, string kind = "grid")
    {
        const string Map = "System.Collections.Generic.Dictionary`2";
        const string Pair = "System.ValueTuple`2<Int32,Int32>";
        const string Queue = "System.Collections.Generic.Queue`1";
        const string Stack = "System.Collections.Generic.Stack`1";
        const string Triple = "System.ValueTuple`3<Int32,Int32,Int32>";
        string worklist = Queue;
        readonly HashSet<int> bindings = new();
        Module Module => frame.Method.M;
        int pos;
        Instruction Here => pos < code.Count ? code[pos] : throw Bad("unexpected end");
        Unsupported Bad(string why) => new($"unsupported {kind} traversal at IL_{(pos < code.Count ? code[pos].Pc : code[^1].End):x4}: {why}");
        Instruction Take()
        {
            var x = Here;
            pos++;
            return x;
        }
        void Op(ILOpCode op)
        {
            if (Here.Code != op) throw Bad($"expected {op}, saw {Here.Code}");
            pos++;
        }
        int Constant()
        {
            int c = IntLiteral(Here) ?? throw Bad("an integer literal is required");
            pos++;
            return c;
        }
        void Literal(int value)
        {
            if (Constant() != value) throw Bad($"expected {value}");
        }
        void Load(int slot)
        {
            if (!Here.LoadsLocal || Here.Local != slot) throw Bad($"expected local {slot}");
            pos++;
        }
        void Input()
        {
            if (Here.Argument != input) throw Bad($"expected {kind} input");
            pos++;
        }
        int Bind()
        {
            if (!Here.StoresLocal || !bindings.Add(Here.Local)) throw Bad($"reused {kind} local");
            return Take().Local;
        }
        int Jump(ILOpCode full, ILOpCode compact)
        {
            if (Here.Code != full && Here.Code != compact) throw Bad($"expected {full}");
            return Take().Target;
        }
        void Target(int target)
        {
            if (Here.Pc != target) throw Bad("unexpected branch destination");
        }
        void Back(int header, ILOpCode full, ILOpCode compact)
        {
            if (Jump(full, compact) != header) throw Bad("unexpected back edge");
        }

        void Assign(int slot)
        {
            if (!Here.StoresLocal || Take().Local != slot) throw Bad("wrong assignment target");
        }

        int AddTo(int slot)
        {
            Load(slot);
            int delta = Constant();
            Op(Add);
            Assign(slot);
            return delta;
        }
        void Advance(int slot)
        {
            if (AddTo(slot) != 1) throw Bad("non-unit scan step");
        }

        // F# sometimes emits a branch to a nop on the empty arm and
        // another branch around it. Check both destinations before joining.
        void Join(int skip)
        {
            if (Here.Code is Br or Br_s)
            {
                int next = Take().Target;
                Target(skip); Op(Nop); Target(next);
            }
            else Target(skip);
        }

        void Arg(int i)
        {
            if (Take().Argument != i) throw Bad($"expected argument {i}");
        }

        Callee ResolveCall(ILOpCode op)
        {
            if (Here.Code != op) throw Bad($"expected {op}, saw {Here.Code}");
            return proof.world.Resolve(Module, MetadataTokens.EntityHandle(Take().Operand));
        }

        void Library(ILOpCode op, bool instance, string key, params string[] args)
        {
            var target = ResolveCall(op);
            if (target.Key != key || target.HasThis != instance || !target.TypeArgs.SequenceEqual(args) ||
                target.MethodArgs.Length != 0) throw Bad($"expected {key}, saw {target.Key}");
            if (target.ReferencedAssembly == "System.Runtime.Numerics" && key.StartsWith(Big + "::", StringComparison.Ordinal)
                && target.LocalOwner == null) return;
            proof.RequireFrameworkMember(target);
        }

        void Collection(ILOpCode op, string key, string element)
        {
            var call = ResolveCall(op);
            proof.RequireFrameworkMember(call);
            if (!call.HasThis || call.Key != key || call.MethodArgs.Length != 0 || call.TypeArgs is not [var type] || type != element)
                throw Bad($"expected {key} for {element}, saw {call.Key}");
        }

        TraversalReader Helper(string result, params string[] types)
        {
            var call = ResolveCall(ILOpCode.Call);
            if (call is not { HasThis: false, Def: { } method, MethodArgs: [], TypeArgs: [] } ||
                !call.Sig.ParameterTypes.SequenceEqual(types) || call.Sig.ReturnType != result ||
                method.M != Module || DeclaringType(method) != DeclaringType(frame.Method))
                throw Bad("expected a static helper on the same receiver");
            proof.Interpreted.Add(method);
            return new(proof, new Frame { Method = method, Il = Module.Pe.GetMethodBody(
                Module.R.GetMethodDefinition(method.H).RelativeVirtualAddress).GetILReader() }, proof.NodeBody(method), 0, kind);
        }

        int Address()
        {
            if (Here.Code is not (Ldloca_s or Ldloca)) throw Bad("expected a local address");
            return Take().Operand;
        }

        int FreshAddress()
        {
            int index = Address();
            if (!bindings.Add(index)) throw Bad("expected a fresh address");
            return index;
        }

        void EndBody()
        {
            Op(Ret);
            if (pos != code.Count) throw Bad("extra instructions after the return");
        }

        // C# duplicates the value on the evaluation stack. F# reads the
        // fields through a temporary's address, sometimes out of order.
        int[] Items(int count, string? type = null)
        {
            string tuple = type ?? (count == 2 ? Pair : Triple);
            int temp = Here.StoresLocal ? Bind() : -1;
            int[] slots = new int[count];
            Array.Fill(slots, -1);
            for (int k = 0; k < count; k++)
            {
                if (temp >= 0)
                {
                    if (Here.Code is not (Ldloca or Ldloca_s) || Take().Operand != temp)
                        throw Bad("wrong tuple address");
                }
                else if (k + 1 < count) Op(Dup);
                if (Here.Code != Ldfld) throw Bad("missing tuple field");
                var name = FieldName(Module, Take().Operand);
                int i = -1;
                for (int j = 0; j < count; j++)
                    if (name == tuple + "::Item" + (j + 1)) i = j;
                if (i < 0 || slots[i] >= 0) throw Bad("unexpected tuple field");
                slots[i] = Bind();
            }
            return slots;
        }

        MethodRef Method => frame.Method;
    }
}
