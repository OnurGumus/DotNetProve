using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;

sealed partial class Proof
{
    // using (C#) or use (F#) of an object that isn't an allocation scope:
    //
    //     stloc r;  try { ... leave }  finally { if (r != null) r.Dispose(); }
    //
    // r names the same object for the whole block, so every way out of it
    // calls the Dispose found here (null for a reader's, which is trusted as
    // its other members are). F# also stores r in a second local, Copy (-1
    // for none), and uses an argument directly, without the stloc. Slot
    // counts locals first and then arguments, Copy only locals.
    sealed record CleanupBlock(int Start, int End, int Slot, int Copy, int Pc, MethodRef? Dispose);
    const string DisposeObject = "System.IDisposable::Dispose()Void";

    const string DataReader = "System.Data.Common.DbDataReader";
    const string KnownReader = "a data reader class of the program's own";
    const string UnknownReader = "reading rows beside a value of a class that wasn't found (pass its assembly with --ref)";

    // By assembly too: a program can have a class of the same name. The
    // assembly is often only referenced, not loaded, and its version doesn't
    // matter. netstandard and System.Data forward to System.Data.Common.
    bool TrustedReader(Module m, string type)
    {
        string[] from = type switch
        {
            DataReader => ["System.Data.Common", "netstandard", "System.Data", "ZeroCSharp.Data"],
            "Microsoft.Data.Sqlite.SqliteDataReader" => ["Microsoft.Data.Sqlite", "ZeroCSharp.Data.Sqlite"],
            "Npgsql.NpgsqlDataReader" => ["Npgsql", "ZeroCSharp.Data.PostgreSql"],
            _ => []
        };
        if (from.Length == 0 || world.Types.TryGetValue(type, out var loaded) &&
            (loaded is not { } at || !from.Contains(Identity(at.M)))) return false;
        if (loaded?.M == m) return true;
        var sources = Sources(m, type);
        return sources.Count > 0 && sources.All(source => source is var (name, token) && from.Contains(name) &&
            (type != DataReader || name == "ZeroCSharp.Data" || FrameworkToken(token)));
    }

    // A model given with --shim stands for the assembly it names.
    static string? Identity(Module m) => m.ShimTarget?.Name ?? m.AssemblyName;

    static bool FrameworkToken(string token) =>
        token is "B03F5F7F11D50A3A" or "CC7B13FFCD2DDD51" or "B77A5C561934E089" or "7CEC85D7BEA7798E";

    // The assemblies that m's references to this type name; null for a
    // reference to something else, such as another module.
    static List<(string Name, string Token)?> Sources(Module m, string type)
    {
        var sources = new List<(string, string)?>();
        foreach (var handle in m.R.TypeReferences)
        {
            if (m.TypeName(handle) != type) continue;
            var scope = m.R.GetTypeReference(handle).ResolutionScope;
            while (scope.Kind == HandleKind.TypeReference)
                scope = m.R.GetTypeReference((TypeReferenceHandle)scope).ResolutionScope;
            if (scope.Kind != HandleKind.AssemblyReference) { sources.Add(null); continue; }
            sources.Add(NameAndToken(m.R, (AssemblyReferenceHandle)scope));
        }
        return sources;
    }

    // Does m mean a class of another assembly, so that target's only has the
    // same name? The assembly that m names can forward the class to target.
    bool Elsewhere(Module m, string type, Module target) =>
        Sources(m, type).Exists(source => source is var (name, token) && !Leads(name, token, type, target));

    bool Leads(string assembly, string token, string type, Module target)
    {
        for (var seen = new HashSet<string>(StringComparer.Ordinal); seen.Add(assembly);)
        {
            if (assembly == Identity(target) || KnownSource(assembly, token)) return true;
            if (Forward(assembly, type) is not var (next, key)) return false;
            (assembly, token) = (next, key);
        }
        return false;
    }

    // Classes of these don't have to be read.
    static bool KnownSource(string assembly, string token) =>
        FrameworkToken(token) || assembly is "BflatLib" or "FSharp.Core";

    // Where an assembly forwards a class to. One that has nothing but
    // forwards isn't among the modules, but its file is beside one of them.
    (string Name, string Token)? Forward(string assembly, string type)
    {
        if (world.Modules.Find(read => Identity(read) == assembly) is { } module)
            return Forward(module.R, type);
        // Beside the specs first: they are the last module.
        foreach (string folder in world.Modules.Select(read => read.Folder).Reverse().Distinct())
            if (FileForward(Path.Combine(folder, assembly + ".dll"), type) is { } next) return next;
        return null;
    }

    static (string Name, string Token)? FileForward(string file, string type)
    {
        if (!File.Exists(file)) return null;
        try
        {
            using var pe = new PEReader(File.OpenRead(file));
            return pe.HasMetadata ? Forward(pe.GetMetadataReader(), type) : null;
        }
        catch (Exception e) when (e is BadImageFormatException or IOException or UnauthorizedAccessException)
        {
            return null;
        }
    }

    static (string Name, string Token)? Forward(MetadataReader r, string type)
    {
        // A nested class goes with the class around it.
        string outer = type.Split('/')[0];
        foreach (var handle in r.ExportedTypes)
        {
            var exported = r.GetExportedType(handle);
            if (exported.Implementation.Kind != HandleKind.AssemblyReference) continue;
            string space = r.GetString(exported.Namespace), name = r.GetString(exported.Name);
            if ((space.Length == 0 ? name : space + "." + name) == outer)
                return NameAndToken(r, (AssemblyReferenceHandle)exported.Implementation);
        }
        return null;
    }

    static (string Name, string Token) NameAndToken(MetadataReader r, AssemblyReferenceHandle handle)
    {
        var assembly = r.GetAssemblyReference(handle);
        return (r.GetString(assembly.Name), Convert.ToHexString(assembly.GetAssemblyName().GetPublicKeyToken() ?? []));
    }

    // Can a value of this type, or an element of it, be a data reader class
    // of the program's own? A call on such a value names DbDataReader's
    // method, so the call alone doesn't show the class. Null if we can't
    // tell: only a type whose base classes are all known gives false.
    // user is the method whose type parameters the type may name.
    bool? OwnReader(Module m, string type, HashSet<string> structs, MethodDefinition? user) =>
        OwnReader(m, type, structs, user, new(), inBase: false);

    bool? OwnReader(Module m, string type, HashSet<string>? structs, MethodDefinition? user,
        HashSet<string> seen, bool inBase)
    {
        type = type.TrimEnd('&', '*', '[', ']', ',');
        // A class's own type parameters were checked where it was named.
        if (type.StartsWith('!') && inBase) return false;
        if (type.StartsWith('!'))
        {
            // Only a class constraint lets a T be used as a reader.
            if (user is not { } method) return null;
            if (!seen.Add(type)) return false;
            bool own = type.StartsWith("!!", StringComparison.Ordinal);
            var parameters = own ? method.GetGenericParameters()
                : m.R.GetTypeDefinition(method.GetDeclaringType()).GetGenericParameters();
            bool? found = false;
            foreach (var constraint in m.R.GetGenericParameter(parameters[int.Parse(type.AsSpan(own ? 2 : 1))]).GetConstraints())
                if (found != true && OwnReader(m, m.TypeName(m.R.GetGenericParameterConstraint(constraint).Type),
                        structs, user, seen, inBase) is not false and var other) found = other;
            return found;
        }
        if (World.GenericArgsAt(type) is > 0 and int at && type[^1] == '>')
        {
            bool? found = OwnReader(m, type[..at], structs, user, seen, inBase);
            foreach (string argument in World.SplitArgs(type[(at + 1)..^1]))
                if (found != true && OwnReader(m, argument, structs, user, seen, inBase) is not false and var other) found = other;
            return found;
        }
        if (structs?.Contains(type) == true || TrustedReader(m, type)) return false;
        if (!world.Types.TryGetValue(type, out var loaded))
        {
            // The signature's own names for these types have no namespace.
            if (type is "Object" or "String" or "Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16" or
                "Int32" or "UInt32" or "Int64" or "UInt64" or "Single" or "Double" or "IntPtr" or "UIntPtr" or
                "Void" or "TypedReference" or "fnptr")
                return world.GlobalReferences.Contains(type) ? null : false;
            var sources = Sources(m, type);
            return !Reader(type) && sources.Count > 0 && sources.All(source => source is var (name, token) &&
                (FrameworkToken(token) && !name.StartsWith("System.Data", StringComparison.Ordinal) ||
                 name is "BflatLib" or "FSharp.Core")) ? false : null;
        }
        if (loaded is not { } definition || Elsewhere(m, type, definition.M)) return null;
        // class Order : Entity<Order> comes back to itself.
        if (!seen.Add(type)) return false;
        var parent = definition.M.R.GetTypeDefinition(definition.H).BaseType;
        if (parent.IsNil) return false;
        // Its arguments count too: class Readers : List<KeepingReader>.
        string parentType = definition.M.TypeName(parent);
        return Reader(OpenName(parentType)) ? true : OwnReader(definition.M, parentType, null, null, seen, inBase: true);
    }

    static bool Reader(string type) =>
        type is DataReader or "Microsoft.Data.Sqlite.SqliteDataReader" or "Npgsql.NpgsqlDataReader";

    CleanupBlock? ObjectCleanup(Module m, List<Instruction> code, ImmutableArray<string> locals,
        string[] arguments, int start, int end, Instruction[] handler)
    {
        int copy = -1;
        var rest = handler.AsSpan();
        if (rest is [_, { Code: ILOpCode.Isinst } cast, { StoresLocal: true } kept, ..] &&
            m.TypeName(MetadataTokens.EntityHandle(cast.Operand)) == "System.IDisposable")
        {
            copy = kept.Local;
            rest = rest[3..];
        }
        if (start < 0 || rest is not [var test, { Code: ILOpCode.Brfalse or ILOpCode.Brfalse_s } skip, var receiver,
                { Code: ILOpCode.Callvirt, Call: DisposeObject } dispose, { Code: ILOpCode.Endfinally }, ..] ||
            rest.Length > 6 || rest[^1].Code != ILOpCode.Endfinally ||
            skip.Target < dispose.End || skip.Target > rest[^1].Pc)
            return null;
        int slot = Slot(handler[0]);
        if (slot < 0 || slot == copy || Slot(test) != (copy < 0 ? slot : copy) || Slot(receiver) != Slot(test)) return null;

        // Nothing may replace the object in the block, or reach the block
        // without the store before it. An address taken before the block
        // can't: the calls that accept one here don't keep it.
        bool local = slot < locals.Length;
        int from = code[start].Pc;
        if (local && (start < 1 || !code[start - 1].StoresLocal || code[start - 1].Local != slot)) return null;
        foreach (var i in code)
            if (copy >= 0 && Address(i) == copy ||
                (Address(i) == slot || Stored(i) == slot) && i.Pc >= from && i.Pc < end ||
                local && Reaches(i, code[start - 1].Pc) ||
                Reaches(i, from) && (i.Pc < from || i.Pc >= end))
                return null;

        string type = local ? locals[slot] : arguments[slot - locals.Length];
        // Which Dispose runs depends on the object's own class. Its name
        // has to mean the class this module refers to.
        Callee? made = local && start >= 2 && code[start - 2] is { Code: ILOpCode.Newobj } creation
            ? world.Resolve(m, MetadataTokens.EntityHandle(creation.Operand)) : null;
        if (made != null) type = made.Key[..made.Key.IndexOf("::", StringComparison.Ordinal)];
        if (TrustedReader(m, type)) return new(from, end, slot, copy, dispose.Pc, null);
        bool same;
        if (made is { } ctor)
        {
            same = ctor.Def is { } found && (ctor.LocalOwner == found.M || ctor.ReferencedAssembly == Identity(found.M));
        }
        else same = IsSealed(type) && world.Types.GetValueOrDefault(type)?.M == m;
        if (!same || world.AmbiguousStorage.Contains(type)) return null;
        var target = Override(world.Resolve(m, MetadataTokens.EntityHandle(dispose.Operand)), type);
        if (target.Def is not { } body || OwnershipOf(body) != default) return null;
        return DirectHelper(target with { LocalOwner = m, ReferencedAssembly = Identity(body.M) })
            ? new(from, end, slot, copy, dispose.Pc, body) : null;

        int Slot(Instruction i) => i.LoadsLocal ? i.Local : i.Argument >= 0 ? locals.Length + i.Argument : -1;
        int Stored(Instruction i) => i.StoresLocal ? i.Local
            : i.Code is ILOpCode.Starg or ILOpCode.Starg_s ? locals.Length + i.Operand : -1;
        int Address(Instruction i) => i.Code is ILOpCode.Ldloca or ILOpCode.Ldloca_s ? i.Local
            : i.Code is ILOpCode.Ldarga or ILOpCode.Ldarga_s ? locals.Length + i.Operand : -1;
        static bool Reaches(Instruction i, int pc) => i.Target == pc || i.SwitchTargets?.Contains(pc) == true;
    }
}
