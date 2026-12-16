using System.Diagnostics.Contracts;

static class Discounts
{
    public static int Discount(int price)
    {
        Contract.Requires(price >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return price / 10;
    }

    [Prove]
    static bool Nonnegative(int price)
    {
        Prove.Assume(price >= 0);
        return Discount(price) >= 0;
    }

    public static int ExactDiscount(int price)
    {
        Contract.Requires(price >= 0);
        Contract.Ensures(Contract.Result<int>() == price / 10);
        return price / 10;
    }

    public static int TwoGuarantees(int price)
    {
        Contract.Requires(price >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        Contract.Ensures(Contract.Result<int>() <= Contract.OldValue(price));
        return price / 10;
    }

    static int Receipt(int price)
    {
        Contract.Requires(price >= 0);
        Contract.Ensures(Contract.Result<int>() <= price);
        return TwoGuarantees(price);
    }

    [Prove]
    static bool Limit(int price)
    {
        Prove.Assume(price >= 0);
        return TwoGuarantees(price) <= price;
    }

    static int ZeroDomain(int x)
    {
        Contract.Requires(x == 0);
        Contract.Ensures(Contract.Result<int>() == 0);
        return x / 10;
    }

    static int BadOriginal(int price)
    {
        Contract.Requires(price >= 0);
        Contract.Ensures(Contract.Result<int>() < 0);
        return price / 10;
    }

    static int UnsafeCaller(int price)
    {
        Contract.Requires(price >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return price / 10;
    }

    [Prove] static bool MissingGuard(int price) => UnsafeCaller(price) >= 0;

    static int ExtraSpec(int price)
    {
        Contract.Requires(price >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return price / 10;
    }

    [Prove] static bool CheckBody(int price)
    {
        Prove.Assume(price >= 0);
        return ExtraSpec(price) == price / 10;
    }

    static int HalfDiscount(int price)
    {
        Contract.Requires(price >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return Discount(price) / 2;
    }

    [Prove] static bool CallerOfCaller(int price)
    {
        Prove.Assume(price >= 0);
        return HalfDiscount(price) >= 0;
    }

    enum Tier { Standard, Premium }

    static Tier Membership(string name)
    {
        Contract.Requires(name != null);
        Contract.Ensures(Contract.Result<Tier>() == Tier.Standard || Contract.Result<Tier>() == Tier.Premium);
        return name.Length == 0 ? Tier.Standard : Tier.Premium;
    }

    [Prove] static bool KnownTier(string name)
    {
        Prove.Assume(name != null);
        Tier tier = Membership(name);
        return tier == Tier.Standard || tier == Tier.Premium;
    }

    static string[] Single(string name)
    {
        Contract.Requires(name != null);
        Contract.Ensures(Contract.Result<string[]>() != null);
        return new[] { name };
    }

    [Prove] static bool HasArray(string name)
    {
        Prove.Assume(name != null);
        return Single(name) != null;
    }
}
