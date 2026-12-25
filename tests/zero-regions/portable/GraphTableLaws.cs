// Arithmetic obligations for the SDK patterns checked in ZeroGraphTables.
// These run without the native SDK. Counts are in pointer slots. Native
// storage for the slots and successful allocation are separate obligations.
static class GraphTableLaws
{
    static bool Capacity(nuint n) => n >= 64 && (n & (n - 1)) == 0;

    [Prove]
    static bool ProbeStep(nuint capacity, nuint slot)
    {
        if (!Capacity(capacity) || slot >= capacity) return true;
        nuint next = (slot + 1) & (capacity - 1);
        return next == (slot == capacity - 1 ? 0 : slot + 1);
    }

    [ProveFails("returns false")]
    static bool WrongProbeStep(nuint slot)
    {
        if (slot >= 64) return true;
        return ((slot + 2) & 63) == (slot == 63 ? 0 : slot + 1);
    }

    // Every target (in particular an empty slot) has an offset strictly
    // less than one wrap from the starting slot. Subtraction is modular.
    [Prove]
    static bool ProbeDistance(nuint capacity, nuint start, nuint target)
    {
        if (!Capacity(capacity) || start >= capacity || target >= capacity) return true;
        nuint mask = capacity - 1;
        nuint distance = unchecked(target - start) & mask;
        return distance < capacity && ((start + distance) & mask) == target;
    }

    // Starting at zero, a successful insertion always leaves space for
    // another probe. Growth happens exactly at the halfway point.
    [Prove]
    static bool TableOccupancy(nuint capacity, nuint count)
    {
        if (!Capacity(capacity) || capacity > (~(nuint)0 >> 2) || count >= (capacity >> 1)) return true;
        nuint used = count + 1;
        bool grow = used * 2 > capacity - 1;
        nuint next = grow ? capacity * 2 : capacity;
        return grow == (used == (capacity >> 1)) && Capacity(next) && used < (next >> 1);
    }

    // For any old key and any free destination selected by linear probing,
    // the value is in the matching slot of the second half of each table.
    [Prove]
    static bool RehashSlots(nuint capacity, nuint oldSlot, nuint newSlot)
    {
        if (!Capacity(capacity) || capacity > (~(nuint)0 >> 2) || oldSlot >= capacity) return true;
        nuint mask = capacity * 2 - 1;
        if (newSlot > mask) return true;
        nuint read = capacity + oldSlot, write = mask + 1 + newSlot;
        return read >= capacity && read < capacity * 2 && (read & (capacity - 1)) == oldSlot &&
            write >= capacity * 2 && write < capacity * 4 && (write & mask) == newSlot;
    }

    // A rehashed key is written to an empty slot. Neither store may
    // touch either half of a pair already migrated into this table.
    [Prove]
    static bool RehashPreserves(nuint capacity, nuint occupied, nuint empty)
    {
        if (!Capacity(capacity) || capacity > (~(nuint)0 >> 2)) return true;
        nuint mask = 2 * capacity - 1;
        if (occupied > mask || empty > mask || empty == occupied) return true;
        nuint existingValue = 2 * capacity + occupied;
        nuint newValue = mask + 1 + empty;
        return empty != existingValue && newValue != occupied && newValue != existingValue;
    }

    // An append writes above every prior entry. Popping it must restore
    // the old count and visit that exact index, even across a resize.
    [Prove]
    static bool PendingPush(nuint capacity, nuint count)
    {
        if (capacity > (~(nuint)0 >> 1) || count > capacity) return true;
        nuint next = count == capacity ? (capacity == 0 ? 16 : capacity * 2) : capacity;
        nuint used = count;
        nuint written = used++;
        if (written >= next || used > next || written != count) return false;
        nuint read = --used;
        return read == written && used == count;
    }

    // A pending index stays live through a pop iff it was not the top.
    // Publishing each new mapping before enqueue means only previously
    // unseen objects can add work. Counting both undiscovered and pending
    // objects gives a decreasing measure even for cycles and wide graphs.
    [Prove]
    static bool PendingProgress(nuint count, nuint index, nuint unseen, nuint discovered)
    {
        if (index >= count || unseen > ~(nuint)0 - count || discovered > unseen) return true;
        nuint remaining = count + unseen;
        nuint top = --count;
        if ((top == index) == (index < count)) return false;
        nuint after = count + discovered;
        return after >= count && after + (unseen - discovered) == remaining - 1;
    }
}
