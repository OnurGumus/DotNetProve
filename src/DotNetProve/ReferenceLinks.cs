using System.Collections.Immutable;
using Conditions = System.Collections.Immutable.ImmutableHashSet<Proof.WriteTest>;

sealed partial class Proof
{
    // References on one control-flow edge. A load snapshots the current
    // origin, so a saved child survives a later replacement of its field.
    internal sealed class ReferenceLinks
    {
        readonly ImmutableDictionary<(Receiver Owner, TrackedField Field), WriteSource> _stores;
        public static readonly ReferenceLinks Empty = new(ImmutableDictionary<(Receiver, TrackedField), WriteSource>.Empty);
        ReferenceLinks(ImmutableDictionary<(Receiver, TrackedField), WriteSource> stores) => _stores = stores;

        public IEnumerable<KeyValuePair<(Receiver Owner, TrackedField Field), WriteSource>> Publications =>
            _stores.Where(p => p.Key.Owner.Created == null);

        // Argument positions do not imply distinct objects. A write via
        // one name updates another exactly when their object IDs agree.
        static WriteSource IfSame(Receiver a, Receiver b, WriteSource updated, WriteSource previous)
        {
            if (a.Path != null || a.Position != null || b.Path != null || b.Position != null)
                return updated.Merge(Conditions.Empty, previous, Conditions.Empty);
            var same = new WriteTest(new(a, Identity: true), "=", new(b, Identity: true), false);
            return updated.Merge(Conditions.Empty.Add(same), previous, Conditions.Empty.Add(same with { Negated = true }));
        }

        public WriteSource Read(Receiver owner, TrackedField field)
        {
            if (_stores.TryGetValue((owner, field), out var child)) return child;
            if (owner.Created is { } allocation) return allocation.Links.GetValueOrDefault(field);

            // This name has not yet been written on this edge. A different
            // argument could already have replaced the same physical field.
            var entry = owner.Through(new(field));
            var value = new WriteSource(ImmutableDictionary<Receiver, Conditions>.Empty.Add(entry, Conditions.Empty));
            foreach (var ((other, link), current) in Publications)
                if (link == field) value = IfSame(owner, other, current, value);
            return value;
        }

        public ReferenceLinks Store(Receiver owner, TrackedField field, WriteSource child)
        {
            var changed = _stores.SetItem((owner, field), child);
            if (owner.Created == null)
                foreach (var ((other, link), previous) in Publications)
                    if (link == field && other != owner)
                        changed = changed.SetItem((other, field), IfSame(owner, other, child, previous));
            return new(changed);
        }

        public ReferenceLinks Merge(Conditions path, ReferenceLinks other, Conditions incoming)
        {
            if (this == other) return this;
            var merged = _stores.ToBuilder();
            foreach (var (owner, field) in _stores.Keys.Union(other._stores.Keys))
                merged[(owner, field)] = Read(owner, field).Merge(path, other.Read(owner, field), incoming);
            return new(merged.ToImmutable());
        }
    }
}
