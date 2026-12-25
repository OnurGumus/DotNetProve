using System.Collections.Immutable;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // A move clears a real field. Only the exact framework operation on
    // an immediately preceding field address is recognized.
    const string ExchangeReference = "System.Threading.Interlocked::Exchange(!!0&,!!0)!!0`1";

    readonly record struct Place(Lifetime Root, int Token);
    [Flags]
    enum FieldFact : byte { Unknown = 0, Independent = 1, Missing = 2 }

    // All aliases of an object share its field facts. A join
    // can lose evidence of separation or gain a path with a missing field.
    sealed record ScopeState(ScopeValue[] Values, ImmutableDictionary<Place, FieldFact> Fields);

    static ImmutableDictionary<Place, FieldFact> JoinFields(
        ImmutableDictionary<Place, FieldFact> old, ImmutableDictionary<Place, FieldFact> next)
    {
        if (old == next) return old;
        var joined = old;
        foreach (var key in old.Keys.Union(next.Keys))
        {
            var fact = (FieldFact)OwnershipRules.JoinFieldFacts((int)old.GetValueOrDefault(key),
                (int)next.GetValueOrDefault(key));
            joined = fact == FieldFact.Unknown ? joined.Remove(key) : joined.SetItem(key, fact);
        }
        return joined;
    }

    // Incoming graphs may contain cycles and repeated children. On an
    // unknown input only a sealed flat layout rules out hidden back edges.
    // A sole primitive array has no sibling that could retain its contents.
    static int FlatBufferCount(Module m, int token)
    {
        var field = m.R.GetFieldDefinition((FieldDefinitionHandle)MetadataTokens.EntityHandle(token));
        var type = m.R.GetTypeDefinition(field.GetDeclaringType());
        if ((type.Attributes & TypeAttributes.Sealed) == 0 || !type.GetLayout().IsDefault ||
            (type.Attributes & TypeAttributes.LayoutMask) != TypeAttributes.AutoLayout ||
            type.BaseType.IsNil || m.TypeName(type.BaseType) != "System.Object") return 0;
        int count = 0;
        foreach (var h in type.GetFields())
        {
            var f = m.R.GetFieldDefinition(h);
            if ((f.Attributes & FieldAttributes.Static) != 0) continue;
            string name = f.DecodeSignature(new TypeText(m), null);
            if (PrimitiveRules.Scalar(name)) continue;
            if (!name.EndsWith("[]", StringComparison.Ordinal) || !PrimitiveRules.Scalar(name[..^2])) return 0;
            count++;
        }
        return count;
    }

    // Split projections use their own bits. Whole-object moves and calls
    // must still reach every outstanding view, even after a branch join.
    sealed class ScopeOrigins(int parameters)
    {
        readonly Dictionary<int, Lifetime> sites = new();
        readonly Dictionary<(int Pc, int Parameter), Lifetime> replacements = new();
        readonly Dictionary<Place, Lifetime> children = new();
        readonly HashSet<Lifetime> fresh = new();
        readonly Dictionary<ArrayRange, Lifetime> ranges = new();
        Lifetime rangeBits;
        Lifetime Next() => Origin(parameters + sites.Count + replacements.Count + children.Count + ranges.Count);

        // Each normal ref output is independent of the result and other outputs.
        public Lifetime Replacement(int pc, int parameter)
        {
            var key = (pc, parameter);
            if (!replacements.TryGetValue(key, out var id)) replacements[key] = id = Next();
            return id;
        }

        public bool HasRange(Lifetime value) => (value & rangeBits) != 0;
        public bool IsRange(Lifetime value) =>
            HasRange(value) && (value & ((Origins & ~rangeBits) | Lifetime.Outer)) == 0;

        // Range bits belong to one analysis frame. Export the actual
        // intervals and their formal array origins at a return boundary.
        public Lifetime ExportRanges(Lifetime value, bool mutable, HashSet<ArrayRange> results)
        {
            if (!OwnershipRules.MatchesSpan((ulong)value, (ulong)rangeBits, mutable))
                return Lifetime.None;
            var sources = value & ~Origins;
            foreach (var (range, bit) in ranges)
            {
                if ((value & bit) == 0) continue;
                // Parent bits have meaning only in this frame.
                results.Add(range with { Ancestors = 0, CursorSite = -1 });
                if (results.Count > OwnershipRules.MaxOrigins)
                    throw new Unsupported("too many possible returned span ranges");
                sources |= range.Root;
            }
            return sources;
        }

        public Lifetime Borrow(ArrayRange view, out Lifetime conflicts)
        {
            if (!ranges.TryGetValue(view, out var id))
            {
                ranges[view] = id = Next();
                rangeBits |= id;
            }
            conflicts = Conflicts(view) & ~view.Ancestors;
            return id;
        }

        public Lifetime Reborrow(Lifetime source, int? start, int? count, int cursorSite, out Lifetime conflicts)
        {
            Lifetime views = 0;
            conflicts = 0;
            // Branches may select different slices of the same input.
            // Snapshot the alternatives before registering new projections.
            foreach (var (parent, bit) in ranges.Where(pair => (source & pair.Value) != 0).ToArray())
            {
                var child = parent.Child(bit, start, count) with { CursorSite = cursorSite };
                views |= Borrow(child, out var affected);
                conflicts |= affected;
            }
            return views;
        }

        public Lifetime RangeRoots(Lifetime value)
        {
            Lifetime roots = 0;
            foreach (var (range, bit) in ranges)
                if ((value & bit) != 0) roots |= range.Root;
            return roots;
        }

        public Lifetime Descendants(Lifetime parent)
        {
            Lifetime children = 0;
            foreach (var (range, bit) in ranges)
                if ((range.Ancestors & parent) != 0) children |= bit;
            return children;
        }

        public bool MayAlias(Lifetime left, Lifetime right)
        {
            if ((Expand(left) & Expand(right) & Origins) != 0) return true;
            if (!HasRange(left) || !HasRange(right)) return false;
            foreach (var (range, bit) in ranges)
                if ((bit & left) != 0 && (Conflicts(range) & right) != 0) return true;
            return false;
        }

        public Lifetime Conflicts(ArrayRange view)
        {
            // Compare against the requested range only. Overlap is not
            // transitive, so a previous wide slice cannot link two halves.
            var conflicts = view.Root;
            foreach (var (existing, bit) in ranges)
                if (view.Overlaps(existing)) conflicts |= bit;
            return conflicts;
        }

        public Lifetime Site(int pc)
        {
            if (!sites.TryGetValue(pc, out var id)) sites[pc] = id = Next();
            return id;
        }

        // A local or argument whose address is taken. Its key cannot be a pc.
        public Lifetime Local(int slot) => Site(-1 - slot);
        public Lifetime LocalViews(int slot) =>
            sites.TryGetValue(-1 - slot, out var id) ? Expand(id) & ~id : 0;

        // Views of storage inside these objects: scalar fields, and elements
        // of an array that was reached through a shared view of the object.
        // Without a token of this module, any of them may be affected.
        public Lifetime InnerViews(Lifetime owners, int? token = null)
        {
            bool known = token is int t && MetadataTokens.EntityHandle(t).Kind == HandleKind.FieldDefinition;
            Lifetime views = 0;
            foreach (var (range, bit) in ranges)
                if ((range.Root & owners) != 0 && (!known || range.Field == token)) views |= bit;
            return views;
        }

        // Everything that may name the same storage as these references.
        public Lifetime SameStorage(Lifetime references)
        {
            Lifetime views = 0;
            foreach (var (range, bit) in ranges)
                if ((bit & references) != 0) views |= Conflicts(range) & ~range.Ancestors;
            return views;
        }

        public void RegisterContainer(Lifetime root) => fresh.Add(root & Origins);
        public bool LocalContainer(Lifetime root) => fresh.Contains(root & Origins);

        public Lifetime Project(Place field)
        {
            if (!children.TryGetValue(field, out var bit)) children[field] = bit = Next();
            return bit;
        }

        public Lifetime Existing(Place field) => children.GetValueOrDefault(field);

        public Lifetime Expand(Lifetime roots)
        {
            foreach (var (field, bit) in children)
                if ((roots & field.Root) != 0) roots |= bit;
            foreach (var (range, bit) in ranges)
                if ((roots & range.Root) != 0) roots |= bit;
            return roots;
        }

        public Lifetime ToRoots(Lifetime value)
        {
            foreach (var (field, bit) in children)
                if ((value & bit) != 0) value = (value & ~bit) | field.Root;
            return value;
        }
    }
}
