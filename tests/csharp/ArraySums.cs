using System.Linq;

public static class ArraySums
{
    [Prove]
    static bool InvoiceTotal(decimal net)
    {
        Prove.Assume(net >= 0m && net <= 1000m);
        var amounts = new decimal[2];
        amounts[0] = net;
        amounts[1] = 2.75m;
        return amounts.Sum() >= net;
    }

    [Prove]
    static bool TotalCents(int[] cents)
    {
        Prove.Assume(cents != null && cents.All(x => x >= 0));
        return cents.Sum(x => (long)x) >= 0;
    }

    [Prove]
    static bool LineCount(int[] units)
    {
        Prove.Assume(units != null && units.Length <= 100 && units.All(x => x >= 1 && x <= 20));
        return units.Sum() >= units.Length;
    }

    [Prove]
    static bool FlatShipping(int[] units, long shipping)
    {
        Prove.Assume(units != null && units.Length == 2);
        Prove.Assume(shipping >= 0 && shipping <= 100);
        return units.Sum(x => x + shipping) == (long)units[0] + units[1] + 2 * shipping;
    }

    [Prove]
    static bool EmptyInvoice()
    {
        var lines = new int[0];
        return lines.Sum() == 0 && lines.Sum(x => 1 / x) == 0 && new decimal[0].Sum() == 0m;
    }

    [Prove]
    static bool OneOrNone(long[] lines)
    {
        Prove.Assume(lines != null && lines.Length <= 1);
        return lines.Sum() == (lines.Length == 0 ? 0L : lines[0]);
    }

    [Prove]
    static bool Discount(decimal rebate)
    {
        Prove.Assume(rebate >= 0m && rebate <= 1m);
        var amounts = new decimal[1];
        amounts[0] = 10m;
        return amounts.Sum(x => x - rebate) == 10m - rebate;
    }

    [ProveFails("overflows (checked arithmetic)")]
    static int OverflowBeforeRefund()
    {
        var lines = new int[3];
        lines[0] = int.MaxValue;
        lines[1] = 1;
        lines[2] = -1;
        return lines.Sum();
    }

    [ProveFails("overflows (decimal arithmetic)")]
    static decimal DecimalSumOverflow()
    {
        var amounts = new decimal[2];
        amounts[0] = decimal.MaxValue;
        amounts[1] = 1m;
        return amounts.Sum();
    }

    [ProveFails("divides by zero")]
    static int InvalidRate()
    {
        var lines = new int[2];
        lines[0] = 1;
        return lines.Sum(x => 10 / x);
    }

    [ProveFails("returns false")]
    static bool IgnoresRefund()
    {
        var lines = new int[2];
        lines[0] = 10;
        lines[1] = -1;
        return lines.Sum() == 10;
    }

    [ProveFails("calls System.Linq.Enumerable::Sum on null")]
    static int MissingLines() => Enumerable.Sum((int[])null);

    [ProveFails("calls System.Linq.Enumerable::Sum with a null selector")]
    static int MissingSelector() => new int[0].Sum((System.Func<int, int>)null);

    [ProveFails("skipped: Sum requires a read-only numeric selector")]
    static int ChangesTotal()
    {
        int count = 0;
        return new int[2].Sum(x => x + ++count);
    }

    [ProveFails("skipped: cannot bound every partial sum against overflow")]
    static long UnboundedAmounts(long[] amounts)
    {
        Prove.Assume(amounts != null);
        return amounts.Sum();
    }

    [ProveFails("skipped: decimal sum without a proven length of at most 8")]
    static decimal UnboundedDecimal(decimal[] amounts)
    {
        Prove.Assume(amounts != null);
        return amounts.Sum();
    }

    [Prove]
    static bool KnownInvoice(decimal[] amounts)
    {
        Prove.Assume(amounts != null && amounts.Length == 2);
        Prove.Assume(amounts[0] == 12.50m);
        Prove.Assume(amounts[1] == 2.75m);
        return amounts.Sum() == 15.25m;
    }

    [ProveFails("skipped: integer sum bounds inconclusive")]
    static bool AssumesFixedPrice(int[] amounts)
    {
        Prove.Assume(amounts != null && amounts.Length == 20 && amounts.All(x => x == 1 || x == 2));
        return amounts.Sum() == 20;
    }

    // A sum on the other branch cannot explain away this division.
    [ProveFails("divides by zero")]
    static int IndependentFailure(int rate)
    {
        if (rate != 0) return new int[9].Sum();
        return 10 / rate;
    }
}
