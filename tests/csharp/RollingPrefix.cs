#nullable enable
using System.Diagnostics.Contracts;
using System.Linq;

static class RollingPrefixChecks
{
    // Each lane accumulates the XOR of every other element. The two
    // initial slots cover the empty even and odd lanes.
    static int[] Lanes(int[] input)
    {
        var lane = new int[input.Length + 2];
        for (int i = 0; i < input.Length; i++)
        {
            Prove.Invariant(lane[0] == 0 && lane[1] == 0);
            Prove.Invariant(Contract.ForAll(0, i, k => lane[k + 2] == (lane[k] ^ input[k])));
            lane[i + 2] = lane[i] ^ input[i];
        }
        return lane;
    }

    static int LastLane(int[] input)
    {
        int older = 0, current = 0;
        for (int i = 0; i < input.Length; i++)
        {
            int next = older ^ input[i];
            older = current;
            current = next;
        }
        return current;
    }

    [Prove, NoThrow, NoOverflow]
    static bool AlternatingXor(int[] input)
    {
        Prove.Assume(input.Length <= 10000);
        var lane = Lanes(input);
        return LastLane(input) == lane[input.Length + 1];
    }

    static int BothLanes(int[] input)
    {
        int older = 0, current = 0;
        for (int i = 0; i < input.Length; i++)
        {
            int next = older ^ current ^ input[i];
            older = current;
            current = next;
        }
        return current;
    }

    [ProveFails("returns false")]
    static bool WrongXorStep(int[] input)
    {
        Prove.Assume(input.Length == 2 && input[0] == 1 && input[1] == 2);
        var lane = Lanes(input);
        return BothLanes(input) == lane[input.Length + 1];
    }

    // After accepting a positive sample, the detector ignores one sample.
    // A rise in the reference count identifies that one-step cooldown.
    static int[] Detections(int[] samples)
    {
        var hits = new int[samples.Length + 2];
        for (int i = 0; i < samples.Length; i++)
        {
            Prove.Invariant(hits[0] == 0 && hits[1] == 0);
            Prove.Invariant(0 <= hits[i + 1] && hits[i + 1] <= i);
            Prove.Invariant(Contract.ForAll(0, i, k => hits[k + 2] == (long)hits[k + 1] +
                (hits[k] >= hits[k + 1] && samples[k] > 0 ? 1 : 0)));
            int count = hits[i + 1];
            hits[i + 2] = hits[i] < count || samples[i] <= 0 ? count : count + 1;
        }
        return hits;
    }

    static int Detect(int[] samples, bool reset)
    {
        int count = 0;
        bool previous = false;
        for (int i = 0; i < samples.Length; i++)
        {
            bool hit = !previous && samples[i] > 0;
            if (hit) count++;
            previous = hit && !reset;
        }
        return count;
    }

    [Prove, NoThrow, NoOverflow]
    static bool PreviousRise(int[] samples)
    {
        Prove.Assume(samples.Length <= 10000);
        var hits = Detections(samples);
        return Detect(samples, false) == hits[samples.Length + 1];
    }

    [ProveFails("returns false")]
    static bool LostCooldown(int[] samples)
    {
        Prove.Assume(samples.Length == 2 && samples[0] == 1 && samples[1] == 1);
        var hits = Detections(samples);
        return Detect(samples, true) == hits[samples.Length + 1];
    }

    // The scan itself is correct. Replaying from entry must still catch
    // a strict comparison when exactly one detection was requested.
    [ProveFails("returns false")]
    static bool StrictThreshold(int[] samples)
    {
        Prove.Assume(samples.Length == 1 && samples[0] == 1);
        var hits = Detections(samples);
        return (Detect(samples, false) > 1) == (hits[samples.Length + 1] >= 1);
    }

    static int[] Totals(int[] input)
    {
        var prefix = new int[input.Length + 1];
        for (int i = 0; i < input.Length; i++)
            prefix[i + 1] = prefix[i] + input[i];
        return prefix;
    }

    static int Sum(int[] input)
    {
        int total = 0;
        for (int i = 0; i < input.Length; i++)
            total += input[i];
        return total;
    }

    // Unchecked integer addition on both sides also covers wraparound.
    [Prove, NoThrow]
    static bool ScalarPrefixSum(int[] input)
    {
        Prove.Assume(input.Length <= 10000);
        var prefix = Totals(input);
        return Sum(input) == prefix[input.Length];
    }

    static int Minimum(int[] input, int seed)
    {
        int sum = 0, lowest = seed;
        for (int i = 0; i < input.Length; i++)
        {
            sum += input[i];
            if (sum < lowest) lowest = sum;
        }
        return lowest;
    }

    // The empty prefix is a candidate even for a nonempty input.
    [Prove, NoThrow, NoOverflow]
    static bool MinimumPrefix(int[] input)
    {
        Prove.Assume(input.Length <= 1024);
        Prove.Assume(Contract.ForAll(0, input.Length, k => -7 <= input[k] && input[k] <= 5));
        int expected = Totals(input).Min();
        return Minimum(input, 0) == expected;
    }

    [ProveFails("returns false")]
    static bool MissingEmptyPrefix(int[] input)
    {
        Prove.Assume(input.Length == 1 && input[0] == 1);
        int expected = Totals(input).Min();
        return Minimum(input, int.MaxValue) == expected;
    }

    // A predicate mentioning the array is only a hint. Its small literal
    // cannot justify a bound on positive inputs.
    [ProveFails("overflows (unchecked add, Int32)"), NoOverflow]
    static bool PrefixOverflow(int[] input)
    {
        Prove.Assume(input.Length == 2 && input[0] == int.MaxValue && input[1] == 1);
        Prove.Assume(Contract.ForAll(0, input.Length, k => input[k] >= -7));
        return Totals(input)[2] == int.MinValue;
    }

    static int Balance(int[] input, int start)
    {
        int right = Sum(input), left = 0;
        for (int i = 0; i < input.Length; i++)
        {
            right -= input[i];
            if (left == right && i >= start) return i;
            left += input[i];
        }
        return -1;
    }

    [Prove, NoThrow, NoOverflow]
    static bool FirstBalance(int[] input)
    {
        Prove.Assume(input.Length <= 1024);
        Prove.Assume(Contract.ForAll(0, input.Length, k => -7 <= input[k] && input[k] <= 5));
        var sums = Totals(input);
        int result = Balance(input, 0);
        return (result == -1 || 0 <= result && result < input.Length &&
            sums[result] == (long)sums[input.Length] - sums[result + 1]) &&
            Contract.ForAll(0, result == -1 ? input.Length : result,
                k => sums[k] != (long)sums[input.Length] - sums[k + 1]);
    }

    [ProveFails("returns false")]
    static bool SkippedBalance(int[] input)
    {
        Prove.Assume(input.Length == 2 && input[0] == 0 && input[1] == 0);
        var sums = Totals(input);
        int result = Balance(input, 1);
        return result == 0 || sums[0] != sums[2] - sums[1];
    }

    [Prove, NoThrow, NoOverflow]
    static bool ReadsKeepScratch(bool[] mask)
    {
        var scratch = new int[1];
        scratch[0] = 42;
        int count = 0;
        for (int i = 0; i < mask.Length; i++)
        {
            Prove.Invariant(0 <= count && count <= i);
            if (mask[i]) count++;
        }
        return scratch[0] == 42;
    }
}
