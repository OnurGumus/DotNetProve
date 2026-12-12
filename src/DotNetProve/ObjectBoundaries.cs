using System.Reflection;
using System.Reflection.Metadata;

sealed partial class Proof
{
    // These are obligations on the program, not calls made by the spec.
    // Keep them out of the graph used to prove termination of recursion.
    public readonly HashSet<string> AssumesInitialized = new();
    public readonly HashSet<string> AssumesInvariant = new();

    bool RequiredField(Slot slot, Module owner, string type) =>
        slot.Kind is 'o' or 'a' or 'z' && slot.Nullness == 1
        || slot.Kind == 'o' && slot.Nullness != 2 && owner != null && NeverNullInFSharp(owner, slot.Type) && AllFSharp(type);

    public bool ChecksInitialization(MethodRef method)
    {
        if (!IsCtor(method)) return false;
        string type = DeclaringType(method);
        if (IsClosureType(type) || StateMachine(method)) return false;
        // Only fields whose non-null ids we model in FirstIds. Structs
        // can be default-initialized without running their constructors.
        try
        {
            return LayoutOf(type) is { IsValueType: false } layout
                && layout.Fields.Any(field => RequiredField(field.Slot, method.M, type));
        }
        catch (Unsupported) { return false; }
    }

    void CheckInitialized(MethodRef ctor, int region, Return ret, string where)
    {
        var layout = _regions[region].Fields;
        foreach (var (name, offset, slot) in layout.Fields)
        {
            if (!RequiredField(slot, ctor.M, layout.Type)) continue;
            Val id = LoadMem(ret.Mem, new(region, Smt.Const((ulong)offset, 64)), 4);
            Cond set = _s.NonZero(id);
            if (set.K != true)
                _obligations.Add(new(ret.Path, set, $"leaves non-null field {layout.Type}::{name} null", where, ctor, -1));
        }
    }

    // A callback can run after its creator returns. Track what it could
    // change even when its capture is too complex to model. Walk holders
    // as well as compiler-generated closures, including cyclic object graphs.
    public HashSet<string> CapturedWriters(MethodRef method, out bool indirect)
    {
        indirect = false;
        var result = new HashSet<string>();
        var m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        if (md.RelativeVirtualAddress == 0 || IsCtor(method) || (md.Attributes & MethodAttributes.Static) != 0)
            return result;
        bool machine = StateMachine(method);
        if (machine)
        {
            // Iterators can also put user code in finally helpers.
            string name = m.R.GetString(md.Name);
            if (name != "MoveNext" && !name.StartsWith("<>m__Finally", StringComparison.Ordinal)) return result;
        }
        else if (!FunctionBody(method) && !(LocalFunction(method) && CalledOutside(method)))
            return result;

        var seen = new HashSet<string>();
        var pending = new Stack<(string Type, int Depth)>();
        pending.Push((DeclaringType(method), 0));
        int directDepth = machine || Captures(method) ? 1 : 0;
        while (pending.TryPop(out var node))
        {
            var (type, depth) = node;
            // Array elements and closed type arguments can be the only
            // evidence of a target. The open holder's field may just be !0.
            // Follow them even when the container is in another assembly.
            if (type.EndsWith(']') && type.LastIndexOf('[') is >= 0 and int bracket)
            {
                pending.Push((type[..bracket], depth + 1));
                continue;
            }
            if (type.EndsWith('>') && World.GenericArgsAt(type) is >= 0 and int lt)
                foreach (string arg in World.SplitArgs(type[(lt + 1)..^1]))
                    pending.Push((arg, depth + 1));
            if (!world.Types.TryGetValue(OpenName(type), out var def) || def is not var (dm, th)) continue;
            // Keep looking at sibling fields after a bad declaration. A
            // skipped writer still invalidates proofs of the other targets.
            try
            {
                if (InvariantOf(type) is { } inv)
                {
                    result.Add(DeclaringType(inv));
                    if (depth != directDepth || DeclaringType(inv) != type) indirect = true;
                }
            }
            catch (Unsupported)
            {
                result.Add(type);
                indirect = true;
            }
            if (!seen.Add(type)) continue;
            var td = dm.R.GetTypeDefinition(th);
            if (!td.BaseType.IsNil) pending.Push((dm.TypeName(td.BaseType), depth + 1));
            foreach (var h in td.GetFields())
            {
                var field = dm.R.GetFieldDefinition(h);
                if ((field.Attributes & FieldAttributes.Static) != 0) continue;
                if (machine && depth == 0 && dm.R.GetString(field.Name) == "<>2__current") continue;
                string ft = field.DecodeSignature(new TypeText(dm), null);
                pending.Push((ft, depth + 1));
            }
        }
        if (result.Count > 0 && !WritesMemory(method)) result.Clear();
        return result;
    }

    // F# represents the unit argument of a thunk as null.
    Slot ParameterSlot(string type, bool callback) =>
        callback && type == "Microsoft.FSharp.Core.Unit" ? new Slot(0, 0, false, 'u') : SlotOf(type);

    // Model one captured receiver plus scalar captures. The remaining
    // parameters are the function's own inputs. More general cases need
    // alias analysis across the captured references, or resumption state.
    Val ClosureReceiver(MethodRef method, string type, Val obj)
    {
        string owner = DeclaringType(method);
        var closure = new Closure(owner, 0);
        var m = method.M;
        bool captured = false;
        foreach (var fh in m.R.GetTypeDefinition(m.R.GetMethodDefinition(method.H).GetDeclaringType()).GetFields())
        {
            var fd = m.R.GetFieldDefinition(fh);
            if ((fd.Attributes & FieldAttributes.Static) != 0) continue;
            string ft = fd.DecodeSignature(new TypeText(m), null);
            string name = m.R.GetString(fd.Name);
            string field = owner + "::" + name;
            if (ft == type && !captured)
            {
                closure.Fields[field] = obj;
                captured = true;
                continue;
            }
            Slot slot;
            try { slot = FunctionalScalar(ft); }
            catch (Unsupported) { throw new Unsupported($"a closure with an additional capture of type {ft}"); }
            int bits = slot.Type == "Boolean" ? 1 : slot.Bits;
            Val v = _s.Fresh("cl_" + SmtName(name), bits);
            _inputs.Add((v.Smt, slot, bits));
            closure.Fields[field] = ReadScalar(v, slot);
        }
        if (!captured) throw new Unsupported("a nested capture of an object with an invariant");
        return new("closure", 0, null, Clo: closure);
    }
}
