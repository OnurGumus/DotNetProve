using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// Task: run the continuations too. Generated: closures, local functions and
// inlined loops whose checked calls belong to this method.
sealed record CallerCheck(bool Task, HashSet<MethodRef> Generated, bool CallerOnly = false);

sealed partial class Proof
{
    // Every body this proof ran, including callbacks and local functions.
    public readonly HashSet<MethodRef> Interpreted = [];

    // C# starts these names with '<' and F# puts '@' in them. An explicit
    // implementation of a generic interface can contain '<' further on.
    static bool CompilerName(MethodRef method)
    {
        var r = method.M.R;
        var md = r.GetMethodDefinition(method.H);
        bool Generated(string name) => name.StartsWith('<') || method.M.IsFSharp && name.Contains('@');
        if (Generated(r.GetString(md.Name))) return true;
        for (var type = md.GetDeclaringType(); !type.IsNil; type = r.GetTypeDefinition(type).GetDeclaringType())
            if (Generated(r.GetString(r.GetTypeDefinition(type).Name))) return true;
        return false;
    }

    // A call inside a closure or local function depends on the guards around
    // its use. Check it as part of the source method that creates it. Keep
    // the generated method when nothing in this assembly refers to it.
    Dictionary<MethodRef, CallerCheck> SourceCallers(Module m, IEnumerable<MethodRef> sites,
        Dictionary<TypeDefinitionHandle, MethodRef> machines)
    {
        var callers = new Dictionary<MethodRef, CallerCheck>();
        (Dictionary<MethodRef, HashSet<MethodRef>> Methods, Dictionary<TypeDefinitionHandle, HashSet<MethodRef>> Types)? uses = null;
        CallerCheck Caller(MethodRef method, bool task)
        {
            if (!callers.TryGetValue(method, out var known)) known = new(false, []);
            return callers[method] = known with { Task = known.Task || task };
        }
        foreach (var site in sites)
        {
            var seen = new HashSet<MethodRef> { site };
            var pending = new Queue<MethodRef>([site]);
            bool found = false;
            while (pending.TryDequeue(out var method))
            {
                bool task = false;
                var source = method;
                if (TaskKickoff(method, machines) is { } kickoff) (source, task) = (kickoff, true);
                IEnumerable<MethodRef> parents = [];
                if (CompilerName(source))
                {
                    uses ??= Uses(m);
                    var type = m.R.GetMethodDefinition(source.H).GetDeclaringType();
                    // Prefer the exact method: C# keeps the lambdas of a
                    // whole class in one type. An F# closure's Invoke is
                    // virtual, so only its type shows who creates it.
                    parents = (uses.Value.Methods.GetValueOrDefault(source) ?? uses.Value.Types.GetValueOrDefault(type) ?? [])
                        .Where(p => p != source);
                }
                if (parents.Any())
                {
                    foreach (var parent in parents)
                        if (seen.Add(parent)) pending.Enqueue(parent);
                    continue;
                }
                found = true;
                var caller = Caller(source, task);
                // The kickoff's own proof already runs its state machine.
                if (source != site && !(task && method == site)) caller.Generated.Add(site);
            }
            // Generated methods that only refer to one another have no
            // source method. Check the call where it is.
            if (!found) Caller(site, false);
        }
        return callers;
    }

    // Which methods call, reference or create each method and type. A type's
    // own members say nothing about who created it.
    (Dictionary<MethodRef, HashSet<MethodRef>>, Dictionary<TypeDefinitionHandle, HashSet<MethodRef>>) Uses(Module m)
    {
        var methods = new Dictionary<MethodRef, HashSet<MethodRef>>();
        var types = new Dictionary<TypeDefinitionHandle, HashSet<MethodRef>>();
        static void Add<T>(Dictionary<T, HashSet<MethodRef>> uses, T key, MethodRef user) where T : notnull
        {
            if (!uses.TryGetValue(key, out var users)) uses[key] = users = [];
            users.Add(user);
        }
        foreach (var h in m.R.MethodDefinitions)
        {
            var md = m.R.GetMethodDefinition(h);
            if (md.RelativeVirtualAddress == 0) continue;
            var user = world.Resolve(m, h).RequireDefinition();
            var owner = md.GetDeclaringType();
            void AddType(TypeDefinitionHandle type)
            {
                if (type != owner) Add(types, type, user);
            }
            var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
            while (il.RemainingBytes > 0)
            {
                int op = il.ReadByte();
                if (op == 0xFE) op = 0xFE00 | il.ReadByte();
                var code = (ILOpCode)op;
                if (code == ILOpCode.Switch)
                {
                    IlDecoder.SkipSwitch(ref il);
                    continue;
                }
                var operand = il;
                il.Offset += OperandSize(code);
                if (InstructionEffects.ReferencesMethod(op) || code == ILOpCode.Ldvirtftn)
                {
                    Callee callee;
                    try { callee = world.Resolve(m, MetadataTokens.EntityHandle(operand.ReadInt32())); }
                    catch (Unsupported) { continue; }
                    if (callee.Def is not { } target || target.M != m) continue;
                    Add(methods, target, user);
                    AddType(m.R.GetMethodDefinition(target.H).GetDeclaringType());
                }
                // F# keeps a closure without captures in a static field.
                else if (code == ILOpCode.Ldsfld &&
                    world.Types.GetValueOrDefault(OpenName(FieldOwner(FieldName(m, operand.ReadInt32())))) is var (module, type) && module == m)
                    AddType(type);
            }
        }
        return (methods, types);
    }
}
