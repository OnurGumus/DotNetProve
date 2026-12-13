using System.Collections.Generic;
using System.Linq;

public static class RecordFolds
{
    public readonly record struct Summary(int Balance, int Accepted, int Rejected);

    [Prove]
    static bool SettleList(int initial, List<int> payments)
    {
        Prove.Assume(initial >= 0 && payments != null && payments.GetType() == typeof(List<int>));
        var result = payments.Aggregate(new Summary(initial, 0, 0), (state, p) =>
            p > 0 && p <= state.Balance
                ? new Summary(state.Balance - p, checked(state.Accepted + 1), state.Rejected)
                : new Summary(state.Balance, state.Accepted, checked(state.Rejected + 1)));
        return result.Balance >= 0 && result.Balance <= initial &&
            result.Accepted >= 0 && result.Rejected >= 0 &&
            checked(result.Accepted + result.Rejected) == payments.Count;
    }

    public sealed record Counts(int Positive, int Other);

    [Prove]
    static bool CountArray(int[] payments)
    {
        Prove.Assume(payments != null);
        var result = payments.Aggregate(new Counts(0, 0), (state, p) =>
            p > 0 ? new Counts(checked(state.Positive + 1), state.Other)
                  : new Counts(state.Positive, checked(state.Other + 1)));
        return checked(result.Positive + result.Other) == payments.Length;
    }
    [Prove]
    static bool EmptySummary(int balance)
    {
        var result = new int[0].Aggregate(new Summary(balance, 2, 3), (s, x) =>
            new Summary(s.Balance / x, 0, 0));
        return result.Balance == balance && result.Accepted == 2 && result.Rejected == 3;
    }

    public sealed record Payment(int Amount, bool Approved);

    [Prove]
    static bool CountApprovals(Payment[] payments)
    {
        Prove.Assume(payments != null);
        var result = payments.Aggregate(new Counts(0, 0), (s, p) =>
            p is not null && p.Approved && p.Amount > 0
                ? new Counts(s.Positive + 1, s.Other)
                : new Counts(s.Positive, s.Other + 1));
        return result.Positive >= 0 && result.Other >= 0 && result.Positive + result.Other == payments.Length;
    }

    public readonly record struct Total(long Amount, int Lines);

    [Prove]
    static bool CreditSummary(List<int> credits)
    {
        Prove.Assume(credits != null && credits.GetType() == typeof(List<int>) && credits.All(x => x >= 0));
        var result = credits.Aggregate(new Total(0, 0), (s, x) =>
            new Total(checked(s.Amount + x), checked(s.Lines + 1)));
        return result.Amount >= 0 && result.Lines == credits.Count;
    }

    public sealed record Receipt(decimal Paid, int Lines);

    [Prove]
    static bool ReceiptTotal()
    {
        var result = new List<int> { 2, 3 }.Aggregate(new Receipt(0m, 0), (s, x) =>
            new Receipt(s.Paid + x * 1.25m, s.Lines + 1));
        return result.Paid == 6.25m && result.Lines == 2;
    }

    [ProveFails("returns false")]
    static bool DoubleCount()
    {
        var result = new List<int> { 4, -1 }.Aggregate(new Counts(0, 0), (s, x) =>
            new Counts(s.Positive + 1, x < 0 ? s.Other + 1 : s.Other));
        return result.Positive + result.Other == 2;
    }

    [ProveFails("skipped: fold invariant inconclusive")]
    static bool MissesZeros(int[] values)
    {
        Prove.Assume(values != null);
        var result = values.Aggregate(new Counts(0, 0), (s, x) =>
            new Counts(x > 0 ? s.Positive + 1 : s.Positive, x < 0 ? s.Other + 1 : s.Other));
        return result.Positive + result.Other == values.Length;
    }

    [ProveFails("overflows (checked arithmetic)")]
    static bool CounterOverflow()
    {
        _ = new List<int> { 1 }.Aggregate(new Counts(int.MaxValue, 0), (s, x) =>
            new Counts(checked(s.Positive + x), s.Other));
        return true;
    }

    public sealed class MutableCount(int count)
    {
        public int Count = count;
    }

    [ProveFails("skipped: a write to an object")]
    static bool ChangedSeed()
    {
        var start = new MutableCount(0);
        var result = new int[0].Aggregate(start, (s, _) => new MutableCount(s.Count + 1));
        start.Count = 1;
        return result.Count == 0;
    }

    public sealed class Dangerous
    {
        public readonly int Value;
        public Dangerous(int value)
        {
            Prove.Assume(value > 0);
            Value = value;
        }
    }

    [ProveFails("skipped: fold requires a read-only accumulator function")]
    static bool ConstructorAssumption()
    {
        var result = new List<int> { 0 }.Aggregate(new Dangerous(1), (s, x) => new Dangerous(x));
        return result.Value > 0;
    }

    [Prove]
    static bool CountWith(int[] payments)
    {
        Prove.Assume(payments != null);
        var result = payments.Aggregate(new Summary(0, 0, 0), (s, p) =>
            p > 0 ? s with { Accepted = s.Accepted + 1 } : s with { Rejected = s.Rejected + 1 });
        return result.Accepted + result.Rejected == payments.Length;
    }

    // The step preserves a count equation whose base case is false.
    [ProveFails("skipped: fold invariant inconclusive")]
    static bool NonzeroStart(int[] values)
    {
        Prove.Assume(values != null && values.Length > 8);
        var result = values.Aggregate(new Counts(1, 0), (s, x) =>
            x > 0 ? new Counts(s.Positive + 1, s.Other) : new Counts(s.Positive, s.Other + 1));
        return result.Positive + result.Other == values.Length;
    }
}
