using System.Linq;

public static class ArrayFolds
{
    [Prove]
    static bool PaymentsNeverOverdraw(int balance, int[] payments)
    {
        Prove.Assume(balance >= 0 && payments != null);
        return payments.Aggregate(balance, (remaining, payment) =>
            payment > 0 && payment <= remaining ? remaining - payment : remaining) >= 0;
    }

    [Prove]
    static bool Withdrawals(long balance, int[] payments, int limit)
    {
        Prove.Assume(balance >= 0 && payments != null);
        long final = payments.Aggregate(balance, (left, p) =>
            p > 0 && p <= limit && p <= left ? checked(left - p) : left);
        return final >= 0 && final <= balance;
    }

    [Prove]
    static bool CountPaid(int[] payments)
    {
        Prove.Assume(payments != null);
        int count = payments.Aggregate(0, (n, p) => p > 0 ? checked(n + 1) : n);
        return count >= 0 && count <= payments.Length;
    }

    [Prove]
    static bool EmptySeed(int[] payments, int seed)
    {
        Prove.Assume(payments != null && payments.Length == 0);
        return payments.Aggregate(seed, (acc, p) => acc / p) == seed;
    }

    [Prove]
    static bool LeftToRight()
    {
        var digits = new int[2];
        digits[0] = 2;
        digits[1] = 3;
        return digits.Aggregate(1, (n, digit) => n * 10 + digit) == 123;
    }

    [ProveFails("returns false")]
    static bool AcceptsOverdraft()
    {
        var payments = new int[2];
        payments[0] = 4;
        payments[1] = 7;
        return payments.Aggregate(10, (left, p) => left - p) >= 0;
    }

    [Prove]
    static bool DecimalPayments(decimal balance, decimal[] payments)
    {
        Prove.Assume(balance >= 0m && payments != null);
        return payments.Aggregate(balance, (left, p) => p > 0m && p <= left ? left - p : left) >= 0m;
    }

    [Prove]
    static bool Smallest(int start, int[] amounts)
    {
        Prove.Assume(amounts != null);
        return amounts.Aggregate(start, (least, x) => x < least ? x : least) <= start;
    }

    [Prove]
    static bool ValidLines(int[] lines)
    {
        Prove.Assume(lines != null && lines.All(x => x >= 0));
        return lines.Aggregate(true, (ok, x) => ok && x >= 0);
    }

    [Prove]
    static bool TotalCredits(int[] amounts)
    {
        Prove.Assume(amounts != null && amounts.All(x => x >= 0));
        return amounts.Aggregate(0L, (total, x) => checked(total + x)) >= 0;
    }

    [ProveFails("overflows (checked arithmetic)")]
    static int FoldOverflow()
    {
        var amounts = new int[1];
        amounts[0] = 1;
        return amounts.Aggregate(int.MaxValue, (x, y) => checked(x + y));
    }

    [ProveFails("divides by zero")]
    static int EveryLine()
    {
        var rates = new int[2];
        rates[0] = 1;
        return rates.Aggregate(0, (n, rate) => n + 10 / rate);
    }

    [ProveFails("calls System.Linq.Enumerable::Aggregate on null")]
    static int MissingSource() => Enumerable.Aggregate((int[])null, 0, (a, x) => a + x);

    [ProveFails("calls System.Linq.Enumerable::Aggregate with a null accumulator")]
    static int MissingFunction() => new int[0].Aggregate(0, (System.Func<int, int, int>)null);

    [ProveFails("skipped: fold requires a read-only accumulator function")]
    static int MutatesState()
    {
        int calls = 0;
        return new int[2].Aggregate(0, (n, x) => n + ++calls);
    }

    [ProveFails("skipped: fold requires a read-only accumulator function")]
    static int AssumesAwayErrors()
    {
        return new int[1].Aggregate(0, (n, x) =>
        {
            Prove.Assume(x != 0);
            return n / x;
        });
    }

    // From zero the first step cannot go negative. The second one can.
    [ProveFails("skipped: fold invariant inconclusive")]
    static bool FirstStepIsNotEnough(int[] lines)
    {
        Prove.Assume(lines != null);
        return lines.Aggregate(0, (n, x) => n == 0 && x > 0 ? 1 : -n) >= 0;
    }

    [ProveFails("skipped: fold invariant inconclusive")]
    static bool IgnoresOverflow(int[] lines)
    {
        Prove.Assume(lines != null);
        _ = lines.Aggregate(1, (n, x) => checked(n + x));
        return true;
    }

    [Prove]
    static bool CountLines(int[] lines)
    {
        Prove.Assume(lines != null);
        return lines.Aggregate(0, (n, _) => checked(n + 1)) == lines.Length;
    }
}
