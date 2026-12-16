#if SELF_PROOF
using System.Reflection.Metadata;

static partial class CallerProofs
{
    // A missing key consumes a position only when the key space itself
    // limits Count. An Int32 ceiling leaves room for other unseen keys.
    [Prove]
    public static bool MissingKeyBudget(bool scalar, bool boolean, int bits, bool missing)
    {
        Prove.Assume(bits >= 0);
        int width = TableRules.EntryBits(boolean, bits);
        int limit = TableRules.CountLimit(scalar, boolean, bits);
        int available = limit < int.MaxValue && missing ? limit - 1 : limit;
        if (!scalar || width >= 31) return limit == int.MaxValue && available == limit;
        long keys = 1L << width;
        return limit == keys && available + (missing ? 1L : 0L) == keys;
    }

    // The packed entry holds one presence bit and 64 payload bits.
    // A floating-point payload can round-trip without making floating
    // equality a supported key comparison. Strings take a separate path.
    [Prove]
    public static bool TableSlots(bool scalar, bool structure, int bits, bool pointer, bool integer)
    {
        Prove.Assume(bits > 0);
        bool key = TableRules.SupportedSlot(scalar, structure, bits, pointer, true, integer);
        bool value = TableRules.SupportedSlot(scalar, structure, bits, pointer, false, integer);
        if (key != (value && integer)) return false;
        if (!scalar || structure || pointer) return !value;
        return value == (1L + bits <= 65);
    }

    // An instance call pops a receiver in addition to its parameters.
    // A module call counts the table as its final parameter. Set.singleton
    // creates a fresh receiver and takes only the element.
    [Prove]
    public static bool TableReceiver(int arity, bool map, bool module, bool instance,
        int parameters, bool singleton)
    {
        Prove.Assume(parameters >= 0 && parameters < int.MaxValue);
        Prove.Assume(!singleton || module && !map);
        bool valid = TableRules.ValidSignature(arity, map, module, instance);
        if (!module && !instance || arity != (map ? 2 : 1)) return !valid;
        if (!valid) return false;
        int args = TableRules.ArgumentCount(parameters, module, singleton);
        if (module && !singleton && parameters == 0) return args == -1;
        int pops = IlRules.CallPops(parameters, !module, (int)ILOpCode.Call);
        return args >= 0 && args + (singleton ? 0L : 1L) == pops;
    }

    // The dispatcher reads args[0] for a key. It also needs args[1]
    // for a map insertion or an out location, including Remove(key, out v).
    [Prove]
    public static bool TableOperands(string op, bool map, int args)
    {
        bool accepted = TableRules.KeyOperation(op, args, map);
        if (args < 1 || args > 2) return !accepted;
        bool read = TableRules.ReadsValue(op, args);
        if (op == "Remove") return accepted && read == (args == 2);
        if (op == "TryGetValue") return read && accepted == (args == 2);
        if (read) return accepted && (op == "Find" || op == "TryFind" || op == "get_Item");
        if (op == "Contains" || op == "ContainsKey") return accepted;
        if (op == "Add" || op == "TryAdd" || op == "set_Item" || op == "Singleton")
            return accepted == (!map || args == 2);
        return !accepted;
    }

    // A mutable removal reuses storage. Persistent removal may rebuild
    // the tree, and TryFind can construct Some even though it only reads.
    [Prove]
    public static bool TableAllocation(string op)
    {
        bool mutable = TableRules.MayAllocate(op, false);
        bool persistent = TableRules.MayAllocate(op, true);
        if (op == "Remove") return !mutable && persistent;
        if (mutable != persistent) return false;
        if (op == "OfList" || op == "Singleton") return persistent;
        if (!TableRules.KeyOperation(op, 2, true)) return !mutable;
        if (TableRules.ReadsValue(op, 2)) return persistent == (op == "TryFind");
        return mutable == (op != "Contains" && op != "ContainsKey");
    }

    // A dictionary setter writes even on a hit, while TryAdd preserves
    // the old value. Only operations returning a Boolean push the flag.
    [Prove]
    public static bool TableWrite(bool map, bool remove, bool tryAdd, bool found)
    {
        Prove.Assume(!tryAdd || map && !remove);
        bool report = TableRules.ReportsChange(remove, tryAdd, map);
        bool writes = remove ? found : !report || !found;
        bool returnsVoid = map && !remove && !tryAdd;
        if (IlRules.CallPushes(returnsVoid, (int)ILOpCode.Callvirt) != (report ? 1 : 0)) return false;
        if (remove) return writes == found;
        if (map && !tryAdd) return writes;
        return writes != found;
    }
}
#endif
