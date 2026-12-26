using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Module
{
    // The bundled attributes live in the global namespace. In particular,
    // an ORM's namespaced OwnedAttribute does not request a lifetime proof.
    public bool HasOwnership(MethodDefinitionHandle method) =>
        Has(R.GetMethodDefinition(method).GetCustomAttributes(), "CheckOwnershipAttribute", exact: true) ||
        Has(R.GetMethodDefinition(method).GetCustomAttributes(), "BorrowedReceiverAttribute", exact: true) ||
        Has(R.GetMethodDefinition(method).GetCustomAttributes(), "AssumeBorrowedReceiverAttribute", exact: true) ||
        HasOwnershipParameters(method);

    bool HasOwnershipParameters(MethodDefinitionHandle method)
    {
        foreach (var ph in R.GetMethodDefinition(method).GetParameters())
        {
            var attributes = R.GetParameter(ph).GetCustomAttributes();
            if (Has(attributes, "OwnedAttribute", exact: true) ||
                Has(attributes, "OwnedElementsAttribute", exact: true) ||
                Has(attributes, "BorrowedMutAttribute", exact: true) ||
                Has(attributes, "BorrowedAttribute", exact: true) ||
                Has(attributes, "BorrowedMutFromAttribute", exact: true) ||
                Has(attributes, "BorrowedFromAttribute", exact: true)) return true;
        }
        return false;
    }

    // Generic collections and spans have their own ownership models. A
    // reference parameter or result may need a shared library definition.
    public HashSet<AssemblyReferenceHandle> OwnershipSignatureAssemblies()
    {
        var types = new HashSet<string>();
        foreach (var h in R.MethodDefinitions)
        {
            if (!HasOwnershipParameters(h)) continue;
            var signature = R.GetMethodDefinition(h).DecodeSignature(new TypeText(this), null);
            types.Add(signature.ReturnType.TrimEnd('&'));
            foreach (string type in signature.ParameterTypes)
                types.Add(type.TrimEnd('&'));
        }
        var assemblies = new HashSet<AssemblyReferenceHandle>();
        if (types.Count != 0)
            foreach (var h in R.TypeReferences)
                if (R.GetTypeReference(h).ResolutionScope is { Kind: HandleKind.AssemblyReference } scope &&
                    types.Contains(TypeName(h)))
                    assemblies.Add((AssemblyReferenceHandle)scope);
        return assemblies;
    }

    public string AssemblyName => R.IsAssembly ? R.GetString(R.GetAssemblyDefinition().Name) : "";

    // F# inlines only from F# assemblies. The framework and FSharp.Core
    // declare no ownership contracts, so they need no reading for this.
    // Any library can take a System name. Only the framework's keys vouch for one.
    public string? UnreadFSharpDependency(List<Module> loaded)
    {
        if (!R.IsAssembly || !IsFSharp) return null;
        foreach (var h in R.AssemblyReferences)
        {
            var reference = R.GetAssemblyReference(h);
            string name = R.GetString(reference.Name);
            string token = Convert.ToHexString(reference.GetAssemblyName().GetPublicKeyToken() ?? []);
            bool framework = reference.Culture.IsNil &&
                token is "B03F5F7F11D50A3A" or "CC7B13FFCD2DDD51" or "B77A5C561934E089" or "7CEC85D7BEA7798E" &&
                (name is "FSharp.Core" or "mscorlib" or "netstandard" or "System" ||
                 name.StartsWith("System.", StringComparison.Ordinal));
            if (!framework && !loaded.Any(x => x.AssemblyName == name)) return name;
        }
        return null;
    }

    // F# can erase even a call that transfers an argument. Checking only
    // the visible callees misses an inlined helper, especially with --only.
    // The scan depends only on metadata, so every check can share its result.
    // Workers publish one reference: null before the scan and "" for none.
    string? _inlinableContract;

    public string? InlinableOwnershipContract()
    {
        if (_inlinableContract is { } known) return known.Length == 0 ? null : known;
        string found = "";
        // Loading FSharp.Core explicitly (as the proof server does) must
        // not turn its internal byrefs into user ownership contracts.
        bool core = AssemblyName == "FSharp.Core" && R.GetAssemblyDefinition().Culture.IsNil &&
            Convert.ToHexString(R.GetAssemblyDefinition().GetAssemblyName().GetPublicKeyToken() ?? []) == "B03F5F7F11D50A3A";
        if (R.IsAssembly && IsFSharp)
            foreach (var h in R.MethodDefinitions)
            {
                var md = R.GetMethodDefinition(h);
                // An abstract slot has no body that a caller could absorb.
                if (md.RelativeVirtualAddress != 0 && (md.ImplAttributes & MethodImplAttributes.NoInlining) == 0 &&
                    (HasOwnershipParameters(h) || !core && md.DecodeSignature(new TypeText(this), null).ParameterTypes.Any(Proof.ScalarRef)))
                {
                    found = R.GetString(md.Name);
                    break;
                }
            }
        _inlinableContract = found;
        return found.Length == 0 ? null : found;
    }
}

sealed partial class Proof
{
    // High bits identify formal arguments in the current frame. Distinct
    // formal positions do not imply distinct objects. Two borrows may refer
    // to the same caller slot, and a join may retain several origins.
    const Lifetime Origins = Lifetime.Origins;

    static Lifetime Origin(int slot) => slot is >= 0 and < OwnershipRules.MaxOrigins
        ? (Lifetime)OwnershipRules.OriginBit(slot)
        : throw new Unsupported($"ownership analysis supports up to {OwnershipRules.MaxOrigins} parameter and allocation slots");

    bool OwnershipReference(string type)
    {
        if (type.StartsWith(HashSetType + "<", StringComparison.Ordinal) && type.EndsWith('>'))
            return SetElement(type[(HashSetType.Length + 1)..^1]);
        if (type.StartsWith(DictionaryType + "<", StringComparison.Ordinal) && type.EndsWith('>'))
            return World.SplitArgs(type[(DictionaryType.Length + 1)..^1]) is [var key, var value] &&
                DictionaryElements(key, value);
        int start = type.IndexOf('<');
        if (type.EndsWith('>') && start > 0 &&
            type[..start] is ListType or MapType or SetType)
            return PersistentElements(type[..start], World.SplitArgs(type[(start + 1)..^1]));
        if (!type.EndsWith('>') || !(type.StartsWith(ListPrefix, StringComparison.Ordinal) || QueueOrStack(type)))
            return BoxPreservesReference(type);
        var element = type[(type.IndexOf('<') + 1)..^1];
        CheckElementName(element);
        return PrimitiveRules.Scalar(element) || BoxPreservesReference(element);
    }

    Unsupported UnsupportedParameter(Module module, string type, string? modifier = null)
    {
        // Only name a missing dependency when metadata identifies one source.
        // An unsupported layout in a loaded library calls for a different fix.
        if (!world.Types.ContainsKey(type) && Sources(module, type) is [var (assembly, _)] &&
            !world.Modules.Any(m => Identity(m) == assembly))
            return new Unsupported($"ownership parameter type {type} needs {assembly}.dll, which was not found. Pass it with --ref");
        return new Unsupported(modifier == null ? "unsupported ownership parameter of type " + type
            : $"unsupported ownership parameter {modifier} {type}. Remove the modifier or return the new owner with [return: Owned]");
    }

    // A string is immutable. Any other source could be written through a
    // name that the analysis never saw.
    static bool MutableSource(Callee callee, int slot)
    {
        int parameter = slot - (callee.HasThis ? 1 : 0);
        return parameter < 0 || callee.Sig.ParameterTypes[parameter] is not ("String" or "System.String");
    }

    readonly record struct OwnershipContract(Lifetime Owned, Lifetime Mutable, Lifetime Borrowed,
        Lifetime Spans, Lifetime DefaultTables, Lifetime OwnedElements, Lifetime Returns,
        bool ReturnsOwner, bool ReturnsLoan, bool ReturnsSpan, bool Checked = true, Lifetime InferMutable = 0,
        Lifetime ReferenceSlots = 0)
    {
        public bool TakesSlot(int slot) => ReferenceSlots != 0 && (ReferenceSlots & Origin(slot)) != 0;
        public bool NeedsOwnedElements(int slot) => OwnedElements != 0 && (OwnedElements & Origin(slot)) != 0;
        public bool NeedsDefaultTable(int slot) =>
            DefaultTables != 0 && (DefaultTables & Origin(slot)) != 0;
        public bool RequiresOwner(int slot) => Owned != 0 && (Owned & Origin(slot)) != 0;
        public bool RequiresMutable(int slot) => Mutable != 0 && (Mutable & Origin(slot)) != 0;
        public bool AllowsExclusive(Lifetime value, bool move) =>
            // A ref loan can move its contents, subject to the return check.
            OwnershipRules.CanTakeExclusive((ulong)value, (ulong)(Mutable & ~ReferenceSlots), move);
        public bool TakesSpan(int slot) => Spans != 0 && (Spans & Origin(slot)) != 0;
        public bool Lends(int slot) => Borrowed != 0 && (Borrowed & Origin(slot)) != 0;
        public bool Names(int slot) => Returns != 0 && (Returns & Origin(slot)) != 0;
    }

    readonly Dictionary<MethodRef, OwnershipContract> _ownership = new();
    string? _erasedBoundary;

    // A Release build can inline a small F# helper into another F#
    // assembly. The caller's IL then shows no trace of the transfer, so
    // every assembly that was read has to keep its contracts as calls.
    string? ErasedBoundary()
    {
        if (_erasedBoundary is { } known) return known.Length == 0 ? null : known;
        string found = "";
        foreach (var module in world.Modules)
        {
            if (module.InlinableOwnershipContract() is { } helper)
                found = "F# ownership contracts require MethodImplOptions.NoInlining on " + helper +
                    (module == world.Specs ? "" : " in " + module.AssemblyName);
            // A library that was not read could hold such a helper.
            else if (module.UnreadFSharpDependency(world.Modules) is { } missing)
                found = $"F# ownership checks need {missing}.dll to rule out an inlined helper. Pass it with --ref";
            if (found.Length != 0) break;
        }
        _erasedBoundary = found;
        return found.Length == 0 ? null : found;
    }

    bool ScalarSpan(string type) => type.EndsWith('>') &&
        TrySlotOf(type) is { Kind: 'S', Elem: { } element } && PrimitiveRules.Scalar(element);

    // A reference to a number is a span of one element. The modifier states
    // the access: in and ref readonly only read, ref and out may write.
    internal static bool ScalarRef(string type) => type.EndsWith('&') && PrimitiveRules.Scalar(type[..^1]);

    static bool ReadOnlyRef(Module m, Parameter p)
    {
        var attributes = p.GetCustomAttributes();
        return m.Has(attributes, "System.Runtime.CompilerServices.IsReadOnlyAttribute", exact: true) ||
            m.Has(attributes, "System.Runtime.CompilerServices.RequiresLocationAttribute", exact: true);
    }

    // The scalar references of a method, and those it may only read.
    static (Lifetime All, Lifetime ReadOnly) ScalarRefs(Module m, MethodDefinition md, MethodSignature<string> sig)
    {
        Lifetime all = 0, readOnly = 0;
        int offset = sig.Header.IsInstance ? 1 : 0;
        for (int k = 0; k < sig.ParameterTypes.Length; k++)
            if (ScalarRef(sig.ParameterTypes[k])) all |= Origin(k + offset);
        if (all == 0) return default;
        foreach (var h in md.GetParameters())
        {
            var p = m.R.GetParameter(h);
            if (p.SequenceNumber > 0 && ReadOnlyRef(m, p)) readOnly |= Origin(p.SequenceNumber - 1 + offset);
        }
        return (all, all & readOnly);
    }

    // Only an unmarked helper can acquire an inferred requirement. A checked
    // entry point must never silently assume exclusive access to an input.
    // ScopedRef selects candidates. We still check the entire executable body.
    OwnershipContract ScopedHelper(MethodRef method)
    {
        var m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        const string scoped = "System.Runtime.CompilerServices.ScopedRefAttribute";
        var sig = md.DecodeSignature(new TypeText(m), null);
        if (m.HasAttribute(method.H, "NoEscapeAttribute")) return default;
        var (refs, readOnly) = ScalarRefs(m, md, sig);
        if (refs != 0 && ErasedBoundary() is { } problem) throw new Unsupported(problem);
        // The other parameters of a helper with references stay unmarked.
        var unmarked = refs == 0 ? default : new OwnershipContract
            { Spans = refs, Borrowed = readOnly, Mutable = refs & ~readOnly };
        if (!md.Attributes.HasFlag(MethodAttributes.Static)) return unmarked;
        Lifetime spans = 0, writable = 0;
        foreach (var h in md.GetParameters())
        {
            var p = m.R.GetParameter(h);
            if (p.SequenceNumber == 0 || !m.Has(p.GetCustomAttributes(), scoped, exact: true)) continue;
            spans |= Origin(p.SequenceNumber - 1);
        }
        spans &= ~refs; // scoped on a reference says nothing about its access
        if (spans == 0) return unmarked;
        if (sig.ReturnType != "Void" && !PrimitiveRules.Scalar(sig.ReturnType)) return default;
        for (int k = 0; k < sig.ParameterTypes.Length; k++)
        {
            var type = sig.ParameterTypes[k];
            var id = Origin(k);
            if ((spans & id) == 0)
            {
                if (!PrimitiveRules.Scalar(type) && !ScalarRef(type)) return default;
                continue;
            }
            if (!ScalarSpan(type)) return default;
            if (type.StartsWith("System.Span`1<", StringComparison.Ordinal)) writable |= id;
        }
        return new OwnershipContract { Checked = true, Borrowed = spans | readOnly, Spans = spans | refs,
            Mutable = refs & ~readOnly, InferMutable = writable };
    }

    OwnershipContract OwnershipOf(MethodRef method)
    {
        if (_ownership.TryGetValue(method, out var known)) return known;
        if (world.ReceiverWarnings.TryGetValue(method, out var warnings))
            foreach (var warning in warnings) ContractWarnings.Add(new("PROVE012", 0, warning, method));
        var m = method.M;
        if (!m.HasOwnership(method.H) && !world.ReceiverBodies.Contains(method)) return _ownership[method] = ScopedHelper(method);
        if (ErasedBoundary() is { } problem) throw new Unsupported(problem);
        var md = m.R.GetMethodDefinition(method.H);
        var sig = md.DecodeSignature(new TypeText(m), null);
        int offset = sig.Header.IsInstance ? 1 : 0;
        Lifetime owned = 0, mutable = 0, borrowed = 0, spans = 0, defaults = 0, elements = 0, returns = 0;
        bool returnsOwner = false, returnsLoan = false, returnsSpan = false;
        Lifetime referenceSlots = 0;
        if (sig.ReturnType.EndsWith('&')) throw new Unsupported("ownership checks do not support ref returns");
        bool Reference(string type) => !type.EndsWith('&') && OwnershipReference(type);
        bool ExclusiveType(string type) => type is not ("String" or "System.String") && Reference(type);
        var sources = new Dictionary<string, Lifetime>(StringComparer.Ordinal);
        string[]? names = null;
        foreach (var ph in md.GetParameters())
        {
            var p = m.R.GetParameter(ph);
            var attributes = p.GetCustomAttributes();
            if (p.SequenceNumber > 0 && m.Has(attributes, "DefaultComparerAttribute", exact: true) &&
                MutableTable(sig.ParameterTypes[p.SequenceNumber - 1]))
                defaults |= Origin(p.SequenceNumber - 1 + offset);
            bool take = m.Has(attributes, "OwnedAttribute", exact: true);
            bool lend = m.Has(attributes, "BorrowedAttribute", exact: true);
            bool edit = m.Has(attributes, "BorrowedMutAttribute", exact: true);
            if (m.Has(attributes, "OwnedElementsAttribute", exact: true))
            {
                int index = p.SequenceNumber - 1;
                if (index < 0 || index >= sig.ParameterTypes.Length || !(take || edit) || lend ||
                    !QueueOrStack(sig.ParameterTypes[index]))
                    throw new Unsupported("[OwnedElements] needs an [Owned] or [BorrowedMut] queue or stack parameter");
                var sequence = sig.ParameterTypes[index];
                string item = sequence[(sequence.IndexOf('<') + 1)..^1];
                if (item == "String" || !BoxPreservesReference(item))
                    throw new Unsupported("[OwnedElements] requires mutable reference elements");
                elements |= Origin(index + offset);
            }
            if (p.SequenceNumber == 0 && take)
            {
                if (edit || lend || returnsOwner || !ExclusiveType(sig.ReturnType))
                    throw new Unsupported("[return: Owned] requires a supported reference result");
                returnsOwner = true;
            }
            else if (take || lend || edit)
            {
                int index = p.SequenceNumber - 1;
                if (index < 0 || index >= sig.ParameterTypes.Length || take && (lend || edit) || lend && edit)
                    throw new Unsupported("expected exactly one of [Owned], [BorrowedMut] or [Borrowed] on a reference parameter");
                var type = sig.ParameterTypes[index];
                var id = Origin(index + offset);
                if (ScalarRef(type))
                {
                    if (take || edit == ReadOnlyRef(m, p))
                        throw new Unsupported("a ref or out number takes [BorrowedMut], and an in or ref readonly number takes [Borrowed]");
                    continue; // the modifier already grants this access
                }
                if (type.EndsWith('&'))
                {
                    if (take)
                        throw new Unsupported("[Owned] ref would leave the caller pointing to a moved object. Remove ref or return the new owner with [return: Owned]");
                    if (p.Attributes.HasFlag(ParameterAttributes.Out) || edit == ReadOnlyRef(m, p))
                        throw new Unsupported("use [BorrowedMut] ref or [Borrowed] in for an array or object variable");
                    if (!(lend ? Reference(type[..^1]) : ExclusiveType(type[..^1])))
                        throw UnsupportedParameter(m, type[..^1], edit ? "ref" : "in");
                    referenceSlots |= id;
                }
                else if (ScalarSpan(type))
                {
                    if (take || edit && !type.StartsWith("System.Span`1<", StringComparison.Ordinal))
                        throw new Unsupported("only a writable Span<T> can take a mutable loan, and spans cannot take ownership");
                }
                else if (!ArenaHandle(type) && !(lend ? Reference(type) : ExclusiveType(type)))
                    throw UnsupportedParameter(m, type);
                if (take) owned |= id;
                else
                {
                    if (edit) mutable |= id;
                    else borrowed |= id;
                    if (!sources.TryAdd(m.R.GetString(p.Name), id))
                        throw new Unsupported("ambiguous borrowed parameter name");
                }
            }
            bool sharedResult = m.Has(attributes, "BorrowedFromAttribute", exact: true);
            bool loanResult = m.Has(attributes, "BorrowedMutFromAttribute", exact: true);
            if (!sharedResult && !loanResult) continue;
            returnsSpan = ScalarSpan(sig.ReturnType);
            if (returnsSpan && loanResult != sig.ReturnType.StartsWith("System.Span`1<", StringComparison.Ordinal))
                throw new Unsupported("Span<T> needs [BorrowedMutFrom] and ReadOnlySpan<T> needs [BorrowedFrom]");
            if (loanResult && (sharedResult || returnsOwner || !returnsSpan && !ExclusiveType(sig.ReturnType)))
                throw new Unsupported("[BorrowedMutFrom] requires one exclusive return contract");
            returnsLoan = loanResult;
            string marker = loanResult ? "BorrowedMutFrom" : "BorrowedFrom";
            if (returnsOwner) throw new Unsupported("a return cannot be both [Owned] and [BorrowedFrom]");
            if (p.SequenceNumber != 0 || names != null || !returnsSpan && !Reference(sig.ReturnType))
                throw new Unsupported($"[{marker}] requires a reference return");
            foreach (var ah in attributes)
            {
                var a = m.R.GetCustomAttribute(ah);
                if (!m.MatchesAttribute(a, marker + "Attribute")) continue;
                if (names != null) throw new Unsupported($"duplicate [{marker}]");
                var blob = m.R.GetBlobReader(a.Value);
                if (blob.RemainingBytes < 8 || blob.ReadUInt16() != 1)
                    throw new Unsupported($"invalid [{marker}]");
                int count = blob.ReadInt32();
                if (count < 1 || count > sig.ParameterTypes.Length)
                    throw new Unsupported($"[{marker}] needs one or more borrowed parameter names");
                names = new string[count];
                for (int k = 0; k < count; k++)
                    names[k] = blob.ReadSerializedString() ?? throw new Unsupported("missing borrow source");
                if (blob.RemainingBytes != 2 || blob.ReadUInt16() != 0)
                    throw new Unsupported($"invalid [{marker}] arguments");
            }
        }
        // An unmarked input can alias an explicit borrow. Giving it write
        // permission would bypass the shared borrow. Only explicitly named
        // borrows are eligible as sources for a dependent return.
        if (offset != 0) borrowed |= Origin(0);
        var (refs, readOnly) = ScalarRefs(m, md, sig);
        spans |= refs;
        borrowed |= readOnly;
        mutable |= refs & ~readOnly;
        for (int j = 0; j < sig.ParameterTypes.Length; j++)
        {
            var type = sig.ParameterTypes[j];
            if (type.EndsWith('&') && !ScalarRef(type))
            {
                if ((referenceSlots & Origin(j + offset)) == 0)
                    throw new Unsupported("a reference variable requires [BorrowedMut] ref or [Borrowed] in");
                continue;
            }
            if (ScalarSpan(type)) spans |= Origin(j + offset);
            else if (ScalarRef(type) || !ArenaHandle(type) && !OwnershipReference(type)) continue;
            borrowed |= Origin(j + offset) & ~(owned | mutable);
        }

        foreach (var name in names ?? [])
        {
            if (!sources.TryGetValue(name, out var id) || (returns & id) != 0)
                throw new Unsupported(returnsLoan
                    ? "[BorrowedMutFrom] needs a distinct [BorrowedMut] parameter named " + name
                    : "[BorrowedFrom] needs a distinct [Borrowed] or [BorrowedMut] parameter named " + name);
            if (returnsLoan && (id & mutable) == 0)
                throw new Unsupported("[BorrowedMutFrom] needs a [BorrowedMut] parameter named " + name);
            returns |= id;
        }
        if ((returns & mutable & referenceSlots) != 0)
            throw new Unsupported("returning a view from a replaceable ref parameter");
        return _ownership[method] = new(owned, mutable, borrowed, spans, defaults, elements, returns,
            returnsOwner, returnsLoan, returnsSpan, ReferenceSlots: referenceSlots);
    }

    // Accept a field permission only from the actual local definition.
    // Names alone cannot establish that a dependency grants ownership.
    bool OwnedField(Module m, int token)
    {
        var h = MetadataTokens.EntityHandle(token);
        if (h.Kind != HandleKind.FieldDefinition) return false;
        var field = m.R.GetFieldDefinition((FieldDefinitionHandle)h);
        if (!m.Has(field.GetCustomAttributes(), "OwnedAttribute", exact: true)) return false;
        var type = field.DecodeSignature(new TypeText(m), null);
        if ((field.Attributes & FieldAttributes.Static) != 0 || type is "String" or "System.String" ||
            type.EndsWith('&') || !OwnershipReference(type))
            throw new Unsupported("[Owned] requires an instance field of a supported reference type");
        return true;
    }

    // Rebase each checked call on its own parameter positions. This lets
    // us check the callee's declared sources even if actual arguments alias.
    // Keep arena provenance independently of ordinary ownership.
    static Lifetime[] BindArguments(OwnershipContract contract, Lifetime[] actual)
    {
        if (contract == default && !actual.Any(a => (a & Origins) != 0)) return actual;
        var bound = (Lifetime[])actual.Clone();
        for (int k = 0; k < bound.Length; k++)
        {
            // An inferred requirement does not make an untracked object
            // exclusive. Two such arguments may be the same object.
            if (!contract.Checked && (actual[k] & Origins) == 0) continue;
            bool exclusive = contract.RequiresOwner(k) || contract.RequiresMutable(k);
            if (!exclusive && !contract.Lends(k) && (actual[k] & Origins) == 0) continue;
            bound[k] = Origin(k) | (actual[k] & Lifetime.Row) | (exclusive ? Lifetime.Direct : Lifetime.Shared);
        }
        return bound;
    }

    static Lifetime CallerLifetime(Lifetime result, Lifetime[] actual)
    {
        Lifetime mapped = result & ~Origins;
        for (int k = 0; (result & Origins) != 0 && k < actual.Length; k++)
        {
            var id = Origin(k);
            if ((result & id) == 0) continue;
            mapped |= actual[k];
            result &= ~id;
        }
        if ((result & Origins) != 0) throw new Unsupported("unmapped local borrow");
        if ((result & Lifetime.Shared) != 0) mapped &= ~(Lifetime.Direct | Lifetime.Loan);
        else if ((result & Lifetime.Loan) != 0) mapped &= ~Lifetime.Direct;
        return mapped;
    }
}
