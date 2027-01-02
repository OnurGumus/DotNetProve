using System.Collections.Immutable;

// A list's memory is bytes, so reading one item after an insertion asks the
// solver about several shifted addresses. For lists of objects and for
// collection inputs, also keep each version as a function from an index to
// the whole item. Both always describe the same contents.
sealed partial class Proof
{
    readonly Dictionary<(string Memory, int Bytes), string> _listItems = [];
    string InstanceCheck => _s.ItemFunctions ? _s.CheckSat : Smt.CheckInstances;

    // Arbitrary contents behind a header of `header` bytes.
    string ItemMemory(string raw, int header, int bytes, string item)
    {
        string at = $"(bvsub a (_ bv{header} 64))";
        int low = System.Numerics.BitOperations.Log2((uint)bytes);
        string whole = $"({item} ((_ extract 31 0) (bvlshr {at} (_ bv{low} 64))))", value = $"((_ extract {8 * bytes - 1} {8 * bytes - 8}) {whole})";
        for (int k = bytes - 2; k >= 0; k--)
            value = $"(ite (= (bvand {at} (_ bv{bytes - 1} 64)) (_ bv{k} 64)) ((_ extract {8 * k + 7} {8 * k}) {whole}) {value})";
        string memory = _s.MemFn($"(ite (bvult a (_ bv{header} 64)) ({raw} a) {value})");
        _listItems[(memory, bytes)] = item;
        return memory;
    }

    // The items an input holds on entry. Each object's address is aligned
    // and names one that is there already.
    string InputItemMemory(SharedClass? shared, string raw, string name, int bytes, bool nonNull)
    {
        string item = $"{name}_items";
        _s.Defs.Append($"(declare-fun {item} ((_ BitVec 32)) (_ BitVec {8 * bytes}))\n");
        if (shared != null)
        {
            string body = $"(bvand ({item} i) (_ bv{NewObjects - (ulong)shared.Stride} 64))";
            if (nonNull) body = $"(bvor {body} (_ bv{shared.Stride} 64))";
            item = _s.ItemFn(64, body);
        }
        string memory = ItemMemory(raw, shared != null ? AddressBytes : 4, bytes, item);
        if (nonNull) _presentLists.Add(memory);
        return memory;
    }

    string? ListItems(ImmutableDictionary<int, string> mem, int region, int bytes)
    {
        string version = MemoryVersion(mem, region);
        if (_listItems.TryGetValue((version, bytes), out string? known)) return known;
        if (version != ZeroMem() || SharedListOf(_regions[region].Fields?.Type) == null) return null;
        return _listItems[(version, bytes)] = _s.ItemFn(8 * bytes, $"(_ bv0 {8 * bytes})");
    }

    Val LoadItem(ImmutableDictionary<int, string> mem, RefV at, Val index, int bytes) =>
        index.Width == 32 && ListItems(mem, at.Mem, bytes) is { } items ? _s.Name($"({items} {index.Smt})", 8 * bytes) : LoadMem(mem, at, bytes);

    void JoinItems(string merged, Cond c, string a, string b)
    {
        if (_listItems.Count == 0) return;
        foreach (int bytes in new[] { 1, 2, 4, 8 })
            if (_listItems.TryGetValue((a, bytes), out string? x) && _listItems.TryGetValue((b, bytes), out string? y))
                _listItems[(merged, bytes)] = _s.ItemFn(8 * bytes, $"(ite {c.Smt} ({x} i) ({y} i))");
    }

    // ---- counterexamples

    const int FewItems = 3, MaxShiftedQuantifiers = 12;
    readonly HashSet<string> _openRanges = [];

    // A failure often needs only a few items. With every range inside the
    // first indices, a predicate is the conjunction of its instances. Then
    // a model found by the solver is a model of the real question.
    string? FewItemDefinitions(string defs)
    {
        if (_s.Nested || FewItemBounds() is not { Length: > 0 } bounds) return null;
        foreach (var x in _s.Quantifiers)
        {
            string every = string.Join(" ", Enumerable.Range(0, FewItems).Select(k => $"(each_{x.Q} (_ bv{k} 32))"));
            string body = $"({(x.Exists ? "or" : "and")} {every})";
            defs = defs.Replace($"(declare-const {x.Name} Bool)\n", $"(define-fun {x.Name} () Bool {body})\n").Replace(x.Real, body);
        }
        return defs + bounds;
    }

    // Keep every range that isn't inside another one short.
    string FewItemBounds() => _standardLists.Count == 0 && _shared.Count == 0 && !_iterates || _openRanges.Count != 0 ? "" :
        string.Concat(_s.Quantifiers.Where(x => x.Name == $"B_{x.Q}").Select(x =>
            $"(assert (and (bvsle (_ bv0 32) {x.Lo}) (bvsle {x.Hi} (_ bv{FewItems} 32))))\n"));
}
