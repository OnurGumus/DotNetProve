using System.Collections.Immutable;

sealed partial class Proof
{
    // Reference equality distinguishes two newobj instructions even when
    // they initialize identical fields. Links name origins, never SMT ids.
    internal sealed class Allocation(string type, ImmutableDictionary<TrackedField, WriteSource> links)
    {
        public string Type => type;
        public ImmutableDictionary<TrackedField, WriteSource> Links => links;
    }

    Allocation? NewAllocation(Module m, Callee call, List<WriteSource> values)
    {
        var copies = new Dictionary<int, int>();
        if (!DirectHelper(call) || call.Def is not { } ctor || ctor.M.HasAttribute(ctor.H, "IntrinsicAttribute") ||
            !PlainSentinelCtor(m, call, copies)) return null;
        string type = DeclaringType(ctor);
        if (!IsSealed(type)) return null;
        var layout = LayoutOf(type);
        if (layout.Fields.Any(f => f.Slot.Kind != 'o' && (f.Slot.Kind != 's' || IsStruct(f.Slot)))) return null;

        int start = values.Count - call.Sig.ParameterTypes.Length;
        var links = ImmutableDictionary.CreateBuilder<TrackedField, WriteSource>();
        foreach (var (token, parameter) in copies)
        {
            var (_, offset, slot) = Field(m, token);
            if (slot.Kind != 'o') continue;
            var source = values[start + parameter];
            if (!IsSealed(slot.RequireType()) || InvariantOf(slot.RequireType()) != null || source.Targets == null)
                return null;
            links.Add(new(type, offset, slot), source);
        }
        // Local replacements start from a complete constructor graph.
        return links.Count == layout.Fields.Count(f => f.Slot.Kind == 'o') ? new(type, links.ToImmutable()) : null;
    }

    sealed record PublishedLink(RefV At, string Type, Val Child);

    sealed record PublishedEffects(WriteSummary Summary, PublishedLink[] Links);

    ImmutableDictionary<int, string> ApplyPublications(ImmutableDictionary<int, string> mem, MethodRef method,
        Val[] args, PublishedEffects effects)
    {
        // The IL analysis followed the link at each write, reducing the
        // scalar targets to entry paths. Resolve them before installing
        // the final references, even when a parent also has scalar writes.
        if (effects.Summary.Writes.Count != 0)
        {
            try
            {
                if (WritableRoots(args, method, out _) is not { } roots ||
                    ApplyFieldWrites(mem, args, effects.Summary, roots) is not { } changed)
                    return Havoc(mem);
                mem = changed;
            }
            catch (Unsupported) { return Havoc(mem); }
        }

        foreach (var link in effects.Links)
            mem = StoreMem(mem, link.At.Mem, link.At.Offset, ObjectId(link.Child)!, 4);

        // Cache every child under the final memory version of its parent.
        foreach (var link in effects.Links)
        {
            foreach (int k in ObjectRegions(link.Child))
                if (!_regions[k].PreExisting) _escaped.Add(k);
            _loaded[ObjectKey(FieldLocation(mem, link.At), link.Type)] = link.Child;
        }
        return mem;
    }

    // A contract may leave identity unspecified. Refine its result only
    // when every normal return has a known origin. Borrowed paths
    // refer to entry memory, local allocations to their final links.
    Val? InferCallEffects(Callee call, string type, Val[] args, ImmutableDictionary<int, string> mem,
        out ImmutableDictionary<int, string> allocated, out PublishedEffects? effects)
    {
        allocated = ImmutableDictionary<int, string>.Empty;
        effects = null;
        try
        {
            if (!DirectHelper(call) || call.Def is not { } method) return null;
            bool returnsObject = type != "Void" && !(TrySlotOf(type) is { Kind: 's' } scalar && !IsStruct(scalar));
            if (returnsObject && (!IsSealed(type) || TrySlotOf(type) is not { Kind: 'r', Type: not null } ||
                InvariantOf(type) != null)) return null;
            if (!returnsObject && !WritesMemory(method)) return null;
            if (ReferenceEffects(method, 0) is not { } summary ||
                !summary.HasPublication && (!returnsObject || !ReachesOnlyArguments(method))) return null;

            var resolve = EntryReceivers(args, mem);
            var made = new Dictionary<Allocation, Val>();
            var fresh = allocated;

            Val? Materialize(Allocation node, int depth)
            {
                if (made.TryGetValue(node, out var prior)) return prior;
                var children = new List<(TrackedField Field, Val Child)>();
                foreach (var field in node.Links.Keys)
                {
                    var value = Origin(summary.ExitLinks.Read(new(-1, Created: node), field), field.Slot.RequireType(), depth + 1);
                    if (value == null) return null;
                    children.Add((field, value));
                }

                var layout = LayoutOf(node.Type);
                int region = _regions.Count;
                _regions.Add(new($"new {node.Type} from {Short(method.Key)}", Smt.Const((ulong)layout.Size, 64),
                    IsObject: true, Logical: true, Fields: layout, Exact: true));
                // Only the identities are known. Scalar field values still
                // come exclusively from postconditions.
                fresh = fresh.SetItem(region, _s.FreshMem($"havoc{_havocs++}"));
                foreach (var (field, child) in children)
                    fresh = StoreMem(fresh, region, Smt.Const((ulong)field.Offset, 64), ObjectId(child)!, 4);

                // A known child needs no additional object from the input
                // pool. Cache only against the final memory version, so a
                // later field replacement cannot reuse the old reference.
                foreach (var (field, child) in children)
                {
                    foreach (int k in ObjectRegions(child))
                        if (!_regions[k].PreExisting) _escaped.Add(k);
                    var at = new RefV(region, Smt.Const((ulong)field.Offset, 64));
                    _loaded[ObjectKey(FieldLocation(fresh, at), field.Slot.RequireType())] = child;
                }
                return made[node] = new("object", 0, null, Ref: new(region, Smt.Const(0, 64)));
            }

            Val? Origin(WriteSource source, string expected, int depth)
            {
                if (source.Targets == null || depth > MaxDepth) return null;
                Val? result = null;
                Cond any = Cond.False;
                foreach (var (target, tests) in source.Targets)
                {
                    Cond possible = WriteCondition(tests, args, mem, resolve);
                    if (possible.K == false) continue;
                    Val value;
                    if (target.Created is { } node)
                    {
                        if (node.Type != expected || Materialize(node, depth) is not { } obj) return null;
                        value = obj;
                    }
                    else
                    {
                        if (ReceiverRoot(target, args) is not { } root) return null;
                        value = root;
                        for (var step = target.Path; step != null; step = step.Next)
                        {
                            var link = step.Link;
                            if (value.Obj?.Beyond != null || ObjectId(value) is not { } id) return null;
                            Val? selected = null;
                            foreach (int k in ObjectRegions(value))
                            {
                                if (_regions[k].Fields?.Type != link.Owner) return null;
                                var at = new RefV(k, Smt.Const((ulong)link.Offset, 64));
                                var child = LoadObjectReference(mem, at, link.Slot.RequireType());
                                if (child.Obj?.Beyond != null) return null;
                                selected = selected == null ? child : _s.Ite(_s.Compare("=", id, IdOf(k)), child, selected);
                            }
                            if (selected == null) return null;
                            value = selected;
                        }
                        if (ObjectId(value) == null || value.Obj?.Beyond != null ||
                            ObjectRegions(value).Any(k => _regions[k].Fields?.Type != expected)) return null;
                    }
                    // Tests are necessary, not sufficient. If two alternatives
                    // overlap, either may be returned, even on the same inputs.
                    if (result == null) result = value;
                    else
                    {
                        var choose = _s.And(possible, _s.Or(_s.Not(any), _s.FreshBool($"origin{_results++}")));
                        result = _s.Ite(choose, value, result);
                    }
                    any = _s.Or(any, possible);
                }
                return result;
            }

            // Materialize both exits together. A fresh allocation that
            // escapes through a field and the return has just one ID.
            Val? reference = null;
            if (returnsObject)
            {
                if (summary.Returned is not { Targets.Count: > 0 } returned) return null;
                reference = Origin(returned, type, 0);
                if (reference == null) return null;
            }
            if (summary.HasPublication)
            {
                // Resolve all origins from entry memory. Two formals can
                // name one physical field, or a symbolic choice of parents.
                var updates = new Dictionary<(int Region, int Offset), PublishedLink>();
                foreach (var ((owner, field), source) in summary.ExitLinks.Publications)
                {
                    string childType = field.Slot.RequireType();
                    if (resolve(owner) is not { Count: > 0 } parents ||
                        InvariantOf(field.Owner) != null || InvariantOf(childType) != null ||
                        Origin(source, childType, 0) is not { } child || ObjectId(child) == null) return null;
                    foreach (var (k, selected) in parents)
                    {
                        if (_regions[k].Fields?.Type != field.Owner || _constantMem.ContainsKey(k)) return null;
                        var at = new RefV(k, Smt.Const((ulong)field.Offset, 64));
                        var key = (k, field.Offset);
                        var value = child;
                        if (selected.K != true)
                        {
                            var prior = updates.TryGetValue(key, out var update) ? update.Child :
                                LoadObjectReference(mem, at, childType);
                            if (prior.Obj?.Beyond != null) return null;
                            value = _s.Ite(selected, child, prior);
                            if (ObjectId(value) == null) return null;
                        }
                        updates[key] = new(at, childType, value);
                    }
                }
                effects = new(summary, [.. updates.Values]);
            }
            allocated = fresh;
            return reference;
        }
        catch (Unsupported) { return null; }
    }
}
