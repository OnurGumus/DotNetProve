using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    IEnumerable<Mutation> LambdaEdits(MethodRef method, List<Instruction> body)
    {
        var m = method.M;
        var lambdas = new HashSet<MethodRef>();
        foreach (var ins in body)
        {
            if (ins.Code == Ldftn)
            {
                var fn = world.Resolve(m, MetadataTokens.EntityHandle(ins.Operand)).RequireDefinition();
                if (fn.M == m && IsGenerated(fn)) lambdas.Add(fn);
            }
            if (ins.Code is not (Newobj or Ldsfld)) continue;
            string owner = ins.Code == Ldsfld ? FieldOwner(FieldName(m, ins.Operand)) :
                FieldOwner(world.Resolve(m, MetadataTokens.EntityHandle(ins.Operand)).Key);
            if (!ClosureModelled(owner) || world.Types.GetValueOrDefault(owner) is not { } def || def.M != m) continue;
            foreach (var h in m.R.GetTypeDefinition(def.H).GetMethods())
                if (m.R.StringComparer.Equals(m.R.GetMethodDefinition(h).Name, "Invoke"))
                    lambdas.Add(world.Resolve(m, h).RequireDefinition());
        }
        foreach (var fn in lambdas)
        {
            if (Contracts(fn).Has) continue;
            var code = MutationBody(fn, false, switches: true);
            if (code.Any(i => i.Target >= 0 && i.Target <= i.Pc ||
                i.Code is Call or Callvirt && world.Resolve(m, MetadataTokens.EntityHandle(i.Operand)).Key is var key &&
                    (key.StartsWith("Prove::", StringComparison.Ordinal) || key.StartsWith(ContractType, StringComparison.Ordinal)))) continue;
            foreach (var edit in Edits(fn, code))
                yield return edit with { LambdaOwner = method, Change = "lambda: " + edit.Change };
        }
    }

    IEnumerable<Mutation> FieldEdits(MethodRef method, List<Instruction> body)
    {
        var m = method.M;
        var types = new TypeText(m);
        for (int i = 0; i < body.Count; i++)
        {
            var ins = body[i];
            if (ins.Code != Ldfld || MetadataTokens.EntityHandle(ins.Operand).Kind != HandleKind.FieldDefinition) continue;
            var h = (FieldDefinitionHandle)MetadataTokens.EntityHandle(ins.Operand);
            var field = m.R.GetFieldDefinition(h);
            var owner = field.GetDeclaringType();
            if (!RecordState(m.TypeName(owner))) continue;
            string type = field.DecodeSignature(types, null);
            var fields = m.R.GetTypeDefinition(owner).GetFields().Where(other =>
            {
                var candidate = m.R.GetFieldDefinition(other);
                return !candidate.Attributes.HasFlag(FieldAttributes.Static) && candidate.DecodeSignature(types, null) == type;
            }).ToList();
            int index = fields.IndexOf(h);
            string Name(FieldDefinitionHandle handle) => m.R.GetString(m.R.GetFieldDefinition(handle).Name).TrimEnd('@');
            foreach (int neighbour in new[] { index - 1, index + 1 })
                if (neighbour >= 0 && neighbour < fields.Count)
                    yield return new(method, ins.Pc, Name(h) + " -> " + Name(fields[neighbour]),
                        FieldToken: MetadataTokens.GetToken(fields[neighbour]));

            // Swap two adjacent reads from the same receiver. A jump into
            // the second load could execute just half of the swap.
            if (i == 0 || i + 2 >= body.Count || body[i + 2].Code != Ldfld) continue;
            var a = body[i - 1];
            var b = body[i + 1];
            var second = body[i + 2];
            if (IlOperands.ArgumentLoad((int)a.Code, a.Operand) < 0 || a.Code != b.Code || a.Operand != b.Operand
                || body.Any(x => x.Target > a.Pc && x.Target <= second.Pc ||
                    x.SwitchTargets?.Any(t => t > a.Pc && t <= second.Pc) == true)) continue;
            var peer = fields.FirstOrDefault(x => MetadataTokens.GetToken(x) == second.Operand);
            if (peer.IsNil || peer == h) continue;
            string swap = Name(h) + " <-> " + Name(peer);
            yield return new(method, ins.Pc, swap, FieldToken: second.Operand,
                Pair: new(method, second.Pc, swap, FieldToken: ins.Operand));
        }
    }

    // fsc lowers interpolation to a PrintfFormat capture array or a
    // String.Concat initializer. Match the complete sequence of stores
    // and its consumer. Constants inside each expression remain editable.
    HashSet<int> InterpolationSites(MethodRef method, List<Instruction> body, List<Mutation> swaps)
    {
        var m = method.M;
        HashSet<int> hidden = [];
        if (!m.IsFSharp) return hidden;
        var sig = m.R.GetMethodDefinition(method.H).DecodeSignature(new TypeText(m), null);
        // Visit inner initializers first. Their stores consume a different
        // array, even when its element type matches the outer capture.
        Dictionary<int, int> consumers = [];
        for (int i = body.Count - 1; i >= 1; i--)
        {
            if (body[i].Code != Newarr || IntLiteral(body[i - 1]) is not int count || count <= 0) continue;
            var element = MetadataTokens.EntityHandle(body[i].Operand);
            bool boxed = FrameworkType(m, element, "System.Object");
            if (boxed ? i < 2 || body[i - 2].Code != Ldstr ||
                !m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(body[i - 2].Operand)))
                    .Contains("%P(", StringComparison.Ordinal) : !FrameworkType(m, element, "System.String")) continue;

            List<int> constants = [body[i - 1].Pc];
            List<(Instruction Load, int Arg)> holes = [];
            int j = i + 1;
            for (int k = 0; k < count && j + 2 < body.Count && body[j].Code == Dup && IntLiteral(body[j + 1]) == k; k++)
            {
                int start = j + 2;
                int store = start;
                for (; store < body.Count; store++)
                {
                    if (consumers.TryGetValue(store, out int end)) store = end;
                    else if (body[store].Code is Newarr or Stelem && body[store].Operand == body[i].Operand) break;
                }
                if (store == body.Count || body[store].Code != Stelem || boxed && body[store - 1].Code != Box) break;
                constants.Add(body[j + 1].Pc);
                var load = body[start];
                int arg = IlOperands.ArgumentLoad((int)load.Code, load.Operand);
                if (!sig.Header.IsInstance && store == start + (boxed ? 2 : 1) &&
                    arg >= 0 && arg < sig.ParameterTypes.Length && sig.ParameterTypes[arg] == "String")
                    holes.Add((load, arg));
                j = store + 1;
            }
            if (constants.Count - 1 != count || j >= body.Count) continue;
            if (boxed)
            {
                if (body[j].Code != Ldnull || ++j >= body.Count || body[j].Code != Newobj) continue;
                var ctor = world.Resolve(m, MetadataTokens.EntityHandle(body[j].Operand));
                if (!FSharpMember(ctor) || ctor.Key != "Microsoft.FSharp.Core.PrintfFormat`5::.ctor(String,Object[],System.Type[])Void") continue;
            }
            else if (body[j].Code != Call || world.Resolve(m, MetadataTokens.EntityHandle(body[j].Operand)).Key !=
                "System.String::Concat(String[])String") continue;

            consumers.Add(i, j);
            hidden.UnionWith(constants);
            for (int k = 1; k < holes.Count; k++)
            {
                var (first, a) = holes[k - 1];
                var (last, b) = holes[k];
                bool Between(int pc) => pc > first.Pc && pc <= last.Pc;
                if (a == b || body.Any(x => Between(x.Target) || x.SwitchTargets?.Any(Between) == true)) continue;
                string swap = $"arg {a} <-> arg {b}";
                swaps.Add(new(method, first.Pc, swap, Slot: new(true, b, "String"),
                    Pair: new(method, last.Pc, swap, Slot: new(true, a, "String"))));
            }
        }
        return hidden;
    }

    sealed record SlotEdit(bool Argument, int Index, string Type)
    {
        public override string ToString() => (Argument ? "arg " : "local ") + Index;
    }

    // Restrict substitutions to simple argument lists. A local is available
    // only after a definite store on the straight path from body entry.
    IEnumerable<Mutation> ArgumentEdits(MethodRef method, List<Instruction> body)
    {
        var m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        var types = new TypeText(m);
        var parameters = md.DecodeSignature(types, null).ParameterTypes;
        var signature = m.Pe.GetMethodBody(md.RelativeVirtualAddress).LocalSignature;
        var locals = signature.IsNil ? [] : m.R.GetStandaloneSignature(signature).DecodeLocalSignature(types, null);
        var available = parameters.Select((type, i) => new SlotEdit(true, i, type)).ToList();
        bool straight = true;
        for (int i = 0; i < body.Count; i++)
        {
            var ins = body[i];
            if (ins.Target >= 0 || ins.SwitchTargets != null) straight = false;
            if (straight && IlOperands.StoresLocal((int)ins.Code))
            {
                int slot = IlOperands.LocalIndex((int)ins.Code, ins.Operand);
                if (slot >= 0 && slot < locals.Length && !available.Any(x => !x.Argument && x.Index == slot))
                    available.Add(new(false, slot, locals[slot]));
            }
            if (ins.Code is not (Call or Callvirt or Newobj)) continue;
            var call = world.Resolve(m, MetadataTokens.EntityHandle(ins.Operand));
            if (ComparisonType(call) != null || IsClosureType(call.Key)) continue;
            SlotEdit? previous = null;
            for (int k = 1; k <= call.Sig.ParameterTypes.Length && k <= i; k++)
            {
                var load = body[i - k];
                int op = (int)load.Code;
                int arg = IlOperands.ArgumentLoad(op, load.Operand);
                int local = IlOperands.LoadsLocal(op) ? IlOperands.LocalIndex(op, load.Operand) : -1;
                if (arg < 0 && local < 0) break;
                if (arg >= parameters.Length || local >= locals.Length) break;
                var source = arg >= 0 ? new SlotEdit(true, arg, parameters[arg]) : new SlotEdit(false, local, locals[local]);
                if (source.Type.EndsWith('&') || source.Type.EndsWith('*')) break;
                if (previous != null && source.Type == previous.Type && previous != source &&
                    !body.Any(x => x.Target == body[i - k + 1].Pc || x.SwitchTargets?.Contains(body[i - k + 1].Pc) == true))
                {
                    string swap = $"{source} <-> {previous}";
                    yield return new(method, load.Pc, swap, Slot: previous,
                        Pair: new(method, body[i - k + 1].Pc, swap, Slot: source));
                }
                previous = source;
                foreach (var other in available.Where(x => x.Type == source.Type && x != source)
                    .OrderBy(x => Math.Abs(x.Index - source.Index)).Take(2))
                    yield return new(method, load.Pc, $"{source} -> {other}", Slot: other);
                bool option = OpenName(source.Type) == OptionType;
                if (option || source.Type == "String")
                    yield return new(method, load.Pc, $"{source} -> " + (option ? "None" : "null"),
                        Slot: source with { Index = -1 });
            }
        }
    }
}
