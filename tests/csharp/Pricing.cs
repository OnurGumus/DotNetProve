// Business rules on records and enums, contracts carried across calls.

using System.Diagnostics.Contracts;

public enum Tier { Basic, Silver, Gold }

public sealed record Order(int Total, Tier Tier);

public static class Pricing
{
    public static int Discount(Order o)
    {
        Contract.Requires(o is not null && o.Total >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= o.Total);
        return o.Tier switch { Tier.Gold => o.Total / 5, Tier.Silver => o.Total / 10, _ => 0 };
    }

    [Prove]
    static bool DiscountNeverExceedsTotal(int total, Tier t)
    {
        Prove.Assume(total >= 0);
        return Discount(new Order(total, t)) <= total;
    }

    // The caller forgot the precondition.
    [ProveFails("breaks the Requires of")]
    static bool NegativeTotal(int total) => Discount(new Order(total, Tier.Gold)) >= 0;

    // Gold gives more than Silver, which gives more than Basic: wrong at 0..9.
    [ProveFails("returns false")]
    static bool GoldBeatsSilver(int total)
    {
        Prove.Assume(total >= 0);
        return Discount(new Order(total, Tier.Gold)) > Discount(new Order(total, Tier.Silver));
    }
}
