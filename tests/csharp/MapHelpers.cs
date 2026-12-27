#nullable enable
using System.Diagnostics.Contracts;

static class MapHelpers
{
    [NoThrow, NoOverflow]
    static int ApplyFee(int amount)
    {
        Contract.Requires(0 <= amount && amount <= 1_000_000);
        Contract.Ensures(Contract.Result<int>() == amount + 5);
        return amount + 5;
    }

    static int[] Bill(int[] amounts)
    {
        var result = new int[amounts.Length];
        for (int i = 0; i < amounts.Length; i++)
            result[i] = ApplyFee(amounts[i]);
        return result;
    }

    [Prove, NoThrow, NoOverflow]
    static bool EachBill(int[] amounts)
    {
        Prove.Assume(amounts.Length <= 100_000);
        Prove.Assume(Contract.ForAll(0, amounts.Length, i => 0 <= amounts[i] && amounts[i] <= 1_000_000));
        Prove.Modifies(amounts, 0, 0);
        var result = Bill(amounts);
        return result.Length == amounts.Length &&
            Contract.ForAll(0, amounts.Length, i => result[i] == amounts[i] + 5);
    }

    [ProveFails("breaks the Requires of MapHelpers::ApplyFee"), NoThrow]
    static bool InvalidAmount(int[] amounts)
    {
        Prove.Assume(amounts.Length == 1 && amounts[0] == -1);
        return Bill(amounts).Length == 1;
    }

    static int Clamp(int value, int limit) => value < limit ? value : limit;

    static int[] Cap(int[] values, int limit)
    {
        var result = new int[values.Length];
        for (int i = 0; i < values.Length; i++)
            result[i] = Clamp(values[i], limit);
        return result;
    }

    [Prove, NoThrow]
    static bool CappedValues(int[] values, int limit)
    {
        Prove.Assume(values.Length <= 100_000);
        var result = Cap(values, limit);
        return Contract.ForAll(0, values.Length, i => result[i] == (values[i] < limit ? values[i] : limit));
    }

    [ProveFails("breaks its Ensures")]
    static int BrokenAdjustment(int amount)
    {
        Contract.Ensures(Contract.Result<int>() == amount + 5);
        return amount + 6;
    }

    [ProveFails("relies on the contract of MapHelpers::BrokenAdjustment")]
    static bool UsesBrokenAdjustment(int[] amounts, int k)
    {
        Prove.Assume(amounts.Length <= 100_000 && 0 <= k && k < amounts.Length);
        var result = new int[amounts.Length];
        for (int i = 0; i < amounts.Length; i++)
            result[i] = BrokenAdjustment(amounts[i]);
        return result[k] == amounts[k] + 5;
    }

    static int Nondecreasing(int value)
    {
        Contract.Ensures(Contract.Result<int>() >= value);
        return value < 0 ? 0 : value;
    }

    // The contract permits a larger result. Replaying the implementation
    // rules out a concrete failure, but cannot prove the stronger claim.
    [ProveFails("skipped: array map contract inconclusive")]
    static bool WeakAdjustmentContract(int[] values, int k)
    {
        Prove.Assume(values.Length <= 100_000 && 0 <= k && k < values.Length);
        var result = new int[values.Length];
        for (int i = 0; i < values.Length; i++)
            result[i] = Nondecreasing(values[i]);
        return result[k] == (values[k] < 0 ? 0 : values[k]);
    }

    [ProveFails("returns false")]
    static bool ChangedNegativeValue(int[] values)
    {
        Prove.Assume(values.Length == 1 && values[0] == -1);
        var result = new int[values.Length];
        for (int i = 0; i < values.Length; i++)
            result[i] = Nondecreasing(values[i]);
        return result[0] == values[0];
    }

    static int AddOne(int value) => checked(value + 1);

    [NoThrow, ProveFails("overflows (checked arithmetic)")]
    static bool OverflowInMap(int[] values)
    {
        Prove.Assume(values.Length == 1 && values[0] == int.MaxValue);
        var result = new int[values.Length];
        for (int i = 0; i < values.Length; i++)
            result[i] = AddOne(values[i]);
        return result.Length == 1;
    }

    // Same claims as EachBill and CappedValues with the loops moved
    // into the spec. The lambdas capture the arrays and the limit.
    [Prove, NoThrow, NoOverflow]
    static bool CapturedBill(int[] amounts)
    {
        Prove.Assume(amounts.Length <= 100_000);
        Prove.Assume(Contract.ForAll(0, amounts.Length, i => 0 <= amounts[i] && amounts[i] <= 1_000_000));
        Prove.Modifies(amounts, 0, 0);
        var result = new int[amounts.Length];
        for (int i = 0; i < amounts.Length; i++)
            result[i] = ApplyFee(amounts[i]);
        return result.Length == amounts.Length &&
            Contract.ForAll(0, amounts.Length, i => result[i] == amounts[i] + 5);
    }

    [Prove, NoThrow]
    static bool CapturedCap(int[] values, int limit)
    {
        Prove.Assume(values.Length <= 100_000);
        var result = new int[values.Length];
        for (int i = 0; i < values.Length; i++)
            result[i] = Clamp(values[i], limit);
        return Contract.ForAll(0, values.Length, i => result[i] == (values[i] < limit ? values[i] : limit));
    }

    [Prove, NoThrow]
    static bool CapturedOutputLength(int[] values, int delta)
    {
        Prove.Assume(values.Length <= 100_000);
        var result = new int[values.Length];
        for (int i = 0; i < result.Length; i++)
            result[i] = values[i] + delta;
        return Contract.ForAll(0, values.Length, i => result[i] == values[i] + delta);
    }

    [Prove, NoThrow]
    static bool CapturedFlags(int[] values, int limit)
    {
        Prove.Assume(values.Length <= 100_000);
        var flags = new bool[values.Length];
        for (int i = 0; i < values.Length; i++)
            flags[i] = values[i] > limit;
        return Contract.ForAll(0, values.Length, i => flags[i] == (values[i] > limit));
    }

    [ProveFails("returns false")]
    static bool CapturedWrongFee(int[] amounts)
    {
        Prove.Assume(amounts.Length == 1 && amounts[0] == 2);
        var result = new int[amounts.Length];
        for (int i = 0; i < amounts.Length; i++)
            result[i] = amounts[i] + 6;
        return Contract.ForAll(0, amounts.Length, i => result[i] == amounts[i] + 5);
    }

    [ProveFails("writes outside Prove.Modifies")]
    static bool CapturedAlias(int[] input)
    {
        Prove.Assume(input.Length == 1 && input[0] == 7);
        Prove.Modifies(input, 0, 0);
        var output = input;
        for (int i = 0; i < input.Length; i++)
            output[i] = 0;
        return Contract.ForAll(0, input.Length, i => input[i] == output[i]);
    }

    [ProveFails("skipped: a captured variable written twice")]
    static bool CapturedReassigned(int[] input)
    {
        Prove.Assume(input.Length <= 100_000);
        var output = new int[input.Length];
        for (int i = 0; i < input.Length; i++)
            output[i] = input[i] + 1;
        output = input;
        return Contract.ForAll(0, input.Length, i => output[i] == input[i] + 1);
    }
}
