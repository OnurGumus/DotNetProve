using System.Collections.Generic;
using System.Diagnostics.Contracts;

public class TwoSumSolution
{
    public int[] TwoSum(int[] nums, int target)
    {
        var seen = new Dictionary<int, int>();
        for (int j = 0; j < nums.Length; j++)
        {
            if (seen.TryGetValue(target - nums[j], out int i))
                return new[] { i, j };
            seen[nums[j]] = j;
        }
        return new int[0];
    }

    [Prove, NoThrow, NoOverflow]
    static bool FindsPair(int[] nums, int target, int p, int q)
    {
        Prove.Assume(nums != null && nums.Length >= 2 && nums.Length <= 10000);
        Prove.Assume(-1_000_000_000 <= target && target <= 1_000_000_000);
        Prove.Assume(Contract.ForAll(0, nums.Length, t => -1_000_000_000 <= nums[t] && nums[t] <= 1_000_000_000));
        Prove.Assume(0 <= p && p < q && q < nums.Length);
        Prove.Assume((long)nums[p] + nums[q] == target);

        // The caller's array is read-only. The local dictionary can change.
        Prove.Modifies(nums, 0, 0);
        int[] pair = new TwoSumSolution().TwoSum(nums, target);
        return pair.Length == 2 && 0 <= pair[0] && pair[0] < pair[1] &&
            pair[1] < nums.Length && (long)nums[pair[0]] + nums[pair[1]] == target;
    }
}

public static class DictionaryLoops
{
    [Prove]
    static bool LastWrite(int key, int n)
    {
        Prove.Assume(n > 0);
        var d = new Dictionary<int, int>();
        var alias = d;
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Invariant(d.Count == (i == 0 ? 0 : 1));
            Prove.Invariant(i == 0 || (d.ContainsKey(key) && d[key] == i - 1));
            Prove.Decreases(n - i);
            alias[key] = i;
        }
        return d.Count == 1 && d[key] == n - 1;
    }

    // A stale entry map would wrongly prove this after the loop.
    [ProveFails("returns false")]
    static bool StaleEntry()
    {
        var d = new Dictionary<int, int>();
        var alias = d;
        for (int i = 0; i < 1; i++)
        {
            Prove.Invariant(0 <= i && i <= 1);
            Prove.Decreases(1 - i);
            alias[1] = 2;
        }
        return !d.ContainsKey(1);
    }

    [ProveFails("looks up a missing key")]
    static bool MissingInPredicate()
    {
        var d = new Dictionary<int, int> { [0] = 0 };
        Contract.ForAll(0, 2, k => d[k] == k);
        return true;
    }

    [ProveFails("skipped: loop annotations must come first and be read-only")]
    static bool WritesInInvariant()
    {
        var d = new Dictionary<int, int>();
        for (int i = 0; i < 2; i++)
        {
            Prove.Invariant(d.TryAdd(i, i));
            Prove.Decreases(2 - i);
        }
        return true;
    }
}

public static class IndexScans
{
    [Prove, NoThrow, NoOverflow]
    static bool IndexedValue(int[] values, int k)
    {
        Prove.Assume(values != null && 0 <= k && k < values.Length);
        var positions = new Dictionary<int, int>();
        for (int i = 0; i < values.Length; i++)
            positions[values[i]] = i;
        int last = positions[values[k]];
        return k <= last && last < values.Length && values[last] == values[k];
    }

    [Prove, NoThrow, NoOverflow]
    static bool PriorDuplicate(int[] values, int p, int q)
    {
        Prove.Assume(values != null && 0 <= p && p < q && q < values.Length);
        Prove.Assume(values[p] == values[q]);
        Prove.Modifies(values, 0, 0);
        var positions = new Dictionary<int, int>();
        for (int i = 0; i < values.Length; i++)
        {
            if (positions.TryGetValue(values[i], out int previous))
                return 0 <= previous && previous < i && values[previous] == values[i];
            positions[values[i]] = i;
        }
        return false;
    }

    [Prove, NoThrow, NoOverflow]
    static bool XorMatch(int[] values, int mask, int p, int q)
    {
        Prove.Assume(values != null && 0 <= p && p < q && q < values.Length);
        Prove.Assume((values[p] ^ values[q]) == mask);
        Prove.Modifies(values, 0, 0);
        var positions = new Dictionary<int, int>();
        for (int i = 0; i < values.Length; i++)
        {
            if (positions.TryGetValue(mask ^ values[i], out int previous))
                return previous < i && (values[previous] ^ values[i]) == mask;
            positions[values[i]] = i;
        }
        return false;
    }

    static int DistinctCount(int[] values)
    {
        var positions = new Dictionary<int, int>();
        for (int i = 0; i < values.Length; i++)
            positions[values[i]] = i;
        return positions.Count;
    }

    [Prove, NoThrow]
    static bool CountDistinctPair() => DistinctCount(new[] { 1, 2 }) == 2;

    [Prove, NoThrow]
    static bool CountDuplicatePair() => DistinctCount(new[] { 1, 1 }) == 1;

    [Prove, NoThrow]
    static bool CountUniformScan() => DistinctCount(new int[160]) == 1;

    [Prove, NoThrow]
    static bool CountUniformInput(int[] values)
    {
        Prove.Assume(values != null && values.Length > 0);
        Prove.Assume(Contract.ForAll(0, values.Length, k => values[k] == values[0]));
        return DistinctCount(values) == 1;
    }

    [ProveFails("skipped: inferred dictionary")]
    static bool CountTwoKeys(int[] values)
    {
        Prove.Assume(values != null && values.Length == 2 && values[0] == 0 && values[1] == 1);
        return DistinctCount(values) == 2;
    }

    [ProveFails("returns false")]
    static bool IncorrectDistinctCount() => DistinctCount(new[] { 1, 1 }) == 2;

    [ProveFails("returns false")]
    static bool ReusesIndex() => WrongSearch(new[] { 3, 3 });

    [ProveFails("returns false")]
    static bool ReusesSymbolicIndex(int[] values)
    {
        Prove.Assume(values != null && values.Length == 2 && values[0] == 3 && values[1] == 3);
        return WrongSearch(values);
    }

    static bool WrongSearch(int[] values)
    {
        var positions = new Dictionary<int, int>();
        for (int i = 0; i < values.Length; i++)
        {
            if (positions.TryGetValue(values[i], out int previous))
                return previous == i;
            positions[values[i]] = i;
        }
        return true;
    }
}
