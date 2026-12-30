using System.Numerics;

sealed partial class Proof
{
    // Track the original input through persistent edits. A read of the
    // updated version must show the input's old binding, never the edit.
    sealed record MapSource(string Version, string? Type = null, string? Descriptor = null);
    readonly Dictionary<string, MapSource> _mapSources = new();
    sealed record MapLookup(MapSource Source, Slot Key, Slot Value, string Active, string Index, string KeyBits, string Entry);
    readonly List<MapLookup> _mapLookups = new();

    void NoteMapLookup(string version, string[] types, Val key, Val index, Cond path)
    {
        if (_indices.Count != 0 || !_mapSources.TryGetValue(version, out var source)) return;
        var keySlot = SlotOf(types[0]);
        var valueSlot = SlotOf(types[1]);
        if (valueSlot.Number != NumberKind.Bits || keySlot.Kind == 'r' || valueSlot.Kind == 'r') return;
        Val? id = keySlot.Kind == 't' ? StringIdOf(key) : index;
        if (id == null) return;
        // Name terms for the same get-value request as the other arguments.
        // Keep the path so that unexecuted lookups do not supply examples.
        _mapLookups.Add(new(source, keySlot, valueSlot, _s.Name($"(ite {path.Smt} #b1 #b0)", 1).Smt,
            _s.Name(index.Smt, 64).Smt, _s.Name(id.Smt, id.Width).Smt,
            _s.Name($"({source.Version} {index.Smt})", 65).Smt));
    }

    IEnumerable<string> MapReadTerms() => _mapLookups.SelectMany(r =>
        new[] { r.Active, r.Index, r.KeyBits, r.Entry, TableCount(r.Source.Version).Smt, r.Source.Descriptor })
        .OfType<string>().Distinct();

    readonly Dictionary<(string, BigInteger), string> _mapExamples = new();

    void ReadMapExamples(Func<string, string?> value)
    {
        _mapExamples.Clear();
        BigInteger? Read(string expr) => value(expr) is { } bits ? Literal(bits) : null;
        string Display(BigInteger bits, Slot slot)
        {
            if (slot.Kind == 't') slot = slot with { Kind = 'z', Bits = 32 };
            int width = TableRules.EntryBits(slot.Type == "Boolean", slot.Bits);
            return Shown(bits & ((BigInteger.One << width) - 1), slot);
        }
        // Repeated reads of a record field can have different symbolic
        // names for the same descriptor. Combine them in the winning model.
        var active = _mapLookups.Where(r => Read(r.Active) == BigInteger.One);
        foreach (var group in active.GroupBy(r => (r.Source.Type ?? r.Source.Version,
            Descriptor: r.Source.Descriptor == null ? BigInteger.Zero : Read(r.Source.Descriptor))))
        {
            if (group.Key.Descriptor is not { } descriptor ||
                Read(TableCount(group.First().Source.Version).Smt) is not { } count) continue;
            var seen = new HashSet<BigInteger>();
            var entries = new List<string>();
            foreach (var r in group)
            {
                if (Read(r.Index) is not { } index || !seen.Add(index)
                    || Read(r.Entry) is not { } bits || (bits >> 64).IsZero || Read(r.KeyBits) is not { } key) continue;
                entries.Add($"({Display(key, r.Key)}, {Display(bits, r.Value)})");
            }
            if (entries.Count == 0) continue;
            if (count > entries.Count) entries.Add("...");
            _mapExamples[(group.Key.Item1, descriptor)] = $"map [{string.Join("; ", entries)}]";
        }
    }
}
