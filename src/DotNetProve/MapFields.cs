sealed partial class Proof
{
    // Initial immutable maps are arbitrary functions of (descriptor, key).
    // Reserve a disjoint range for versions created or copied in this proof.
    readonly List<(string Type, string Version)> _storedMaps = [];
    readonly Dictionary<(string Type, string Id, bool Required), string> _initialMaps = [];
    bool _mapFunctions;

    Val PackMapField(Val map, Slot slot)
    {
        if (map.IsNullLiteral) return ZeroIndex;
        if (map.Table is not { Region: < 0 } table)
            throw new Unsupported("unknown immutable map in a record field");
        if (table.Descriptor is { } original) return _s.Ite(Smt.NullOf(map), ZeroIndex, original);
        var id = Smt.Const(NewIds + (ulong)_storedMaps.Count, 32);
        _storedMaps.Add((slot.RequireType(), table.Version));
        return _s.Ite(Smt.NullOf(map), ZeroIndex, id);
    }

    Val ReadMapField(Val id, Slot slot)
    {
        if (!_mapFunctions)
        {
            _s.Defs.Append("(declare-fun mapSize ((_ BitVec 32)) (_ BitVec 31))\n" +
                $"(declare-fun mapEntry ((_ BitVec 32) (_ BitVec 64)) {TableSort})\n");
            _mapFunctions = true;
        }
        var key = (slot.RequireType(), id.Smt, slot.MapValues.Required);
        if (!_initialMaps.TryGetValue(key, out string? version))
        {
            var count = _s.Name($"((_ zero_extend 1) (mapSize {id.Smt}))", 32);
            string entry = InitialMapEntry($"(mapEntry {id.Smt} k)", FunctionalTypes(slot.RequireType()), slot.MapValues.Required);
            version = TableVersion(count, $"(ite (= {count.Smt} (_ bv0 32)) {Absent} {entry})");
            _initialMaps.Add(key, version);
        }
        var input = new MapSource(version, slot.RequireType(), id.Smt);
        for (int i = 0; i < _storedMaps.Count; i++)
        {
            if (_storedMaps[i].Type != slot.Type) continue;
            var selected = _s.Compare("=", id, Smt.Const(NewIds + (ulong)i, 32));
            version = JoinTables(selected, _storedMaps[i].Version, version);
        }
        if (_indices.Count == 0 && id.K == null) _mapSources[version] = input;
        return new Val("collection", 0, null, Null: _s.Not(_s.NonZero(id)))
            { Table = new(version, Descriptor: id, RequiredFields: slot.MapValues.RequiredFields) };
    }
}
