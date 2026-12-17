using System.Diagnostics.Contracts;

[Pure]
static class TableRules
{
    // Boolean occupies a byte in memory but only one bit in table entries.
    public static int EntryBits(bool boolean, int storageBits)
    {
        Contract.Requires(storageBits >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        Contract.Ensures(boolean ? Contract.Result<int>() == 1 : Contract.Result<int>() == storageBits);
        return boolean ? 1 : storageBits;
    }

    // A zero sentinel means the key space cannot constrain a signed Int32 count.
    public static ulong Capacity(bool scalar, bool boolean, int bits)
    {
        Contract.Requires(bits >= 0);
        Contract.Ensures(Contract.Result<ulong>() ==
            (!scalar ? 0UL : boolean ? 2UL : bits >= 31 ? 0UL : ConstantBits.Mask(bits) + 1));
        Contract.Ensures(Contract.Result<ulong>() <= int.MaxValue);
        int width = EntryBits(boolean, bits);
        return scalar && width < 31 ? 1UL << width : 0;
    }

    // Before looking at individual keys, the only limit for a wide or
    // non-scalar key space is the nonnegative Int32 count itself.
    public static int CountLimit(bool scalar, bool boolean, int bits)
    {
        Contract.Requires(bits >= 0);
        Contract.Ensures(Contract.Result<int>() ==
            (!scalar ? int.MaxValue : boolean ? 2 : bits >= 31 ? int.MaxValue : 1 << bits));
        ulong capacity = Capacity(scalar, boolean, bits);
        return capacity == 0 ? int.MaxValue : checked((int)capacity);
    }

    public static bool SupportedSlot(bool scalar, bool structure, int bits, bool pointer, bool key, bool integer)
    {
        Contract.Ensures(Contract.Result<bool>() == !(structure || !scalar || bits > 64 || pointer || key && !integer));
        return scalar && !structure && bits <= 64 && !pointer && (!key || integer);
    }

    public static bool MayAllocate(string op, bool persistent)
    {
        Contract.Requires(op != null);
        Contract.Ensures(Contract.Result<bool>() == (op == "Singleton" || op == "OfList" || op == "TryFind"
            || op == "set_Item" || op == "TryAdd" || op == "Add" || persistent && op == "Remove"));
        return op is "Add" or "TryAdd" or "set_Item" or "Singleton" or "OfList" or "TryFind"
            || op == "Remove" && persistent;
    }

    public static bool ValidSignature(int arity, bool map, bool module, bool instance)
    {
        Contract.Ensures(Contract.Result<bool>() ==
            ((arity == 1 && !map || arity == 2 && map) && (module || instance)));
        return arity == (map ? 2 : 1) && (module || instance);
    }

    // Module calls pass the table last, except for constructors such as Singleton.
    public static int ArgumentCount(int parameters, bool module, bool singleton)
    {
        Contract.Requires(parameters >= 0);
        Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() <= parameters);
        Contract.Ensures(module && !singleton ? (long)Contract.Result<int>() + 1 == parameters
            : Contract.Result<int>() == parameters);
        return parameters - (module && !singleton ? 1 : 0);
    }

    public static bool ReadsValue(string op, int arguments)
    {
        Contract.Requires(op != null);
        Contract.Ensures(Contract.Result<bool>() == (op == "Find" || op == "TryFind" || op == "get_Item"
            || op == "TryGetValue" || arguments == 2 && op == "Remove"));
        return op is "get_Item" or "Find" or "TryFind" or "TryGetValue" || op == "Remove" && arguments == 2;
    }

    // Every accepted operation can read the key. Require a second argument
    // for out locations and for insertions that carry a map value.
    public static bool KeyOperation(string op, int arguments, bool map)
    {
        Contract.Requires(op != null);
        Contract.Ensures(Contract.Result<bool>() == (arguments >= 1 && arguments <= 2 &&
            (op == "Contains" || op == "ContainsKey" || op == "get_Item" || op == "Find" || op == "TryFind"
             || op == "Remove" || arguments == 2 && op == "TryGetValue"
             || (!map || arguments == 2) && (op == "Add" || op == "TryAdd" || op == "set_Item" || op == "Singleton"))));
        if (arguments is < 1 or > 2) return false;
        if (op is "Contains" or "ContainsKey" or "Remove") return true;
        if (op == "TryGetValue") return arguments == 2;
        if (op is "Add" or "TryAdd" or "set_Item" or "Singleton") return !map || arguments == 2;
        return ReadsValue(op!, arguments);
    }

    public static bool ReportsChange(bool remove, bool tryAdd, bool map)
    {
        Contract.Ensures(Contract.Result<bool>() == !(map && !remove && !tryAdd));
        return remove || tryAdd || !map;
    }
}
