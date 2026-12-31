using System.Diagnostics.Contracts;

static class Discounts
{
    public static uint CommonBits(uint a, uint b)
    {
        Contract.Ensures(Contract.Result<uint>() == (a & b));
        return a & b;
    }

    public static ulong ChangedBits(ulong a, ulong b)
    {
        Contract.Ensures(Contract.Result<ulong>() == (a ^ b));
        return a ^ b;
    }

    static int Guarded(int n)
    {
        System.ArgumentOutOfRangeException.ThrowIfNegative(n);
        Contract.Ensures(Contract.Result<int>() == n);
        return n;
    }

    public static int GuardedIncrement(int n)
    {
        Contract.Requires(n >= 0 && n <= 100);
        Contract.Ensures(Contract.Result<int>() == n + 1);
        return Guarded(n) + 1;
    }

    public static int ExternalIncrement(int n)
    {
        Contract.Requires(n >= 0 && n <= 100);
        Contract.Ensures(Contract.Result<int>() == n + 1);
        return Identity.Value(n) + 1;
    }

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

    static int StepSize()
    {
        Contract.Ensures(Contract.Result<int>() == 1);
        return 1;
    }

    [Prove] static bool Walk(int length)
    {
        Prove.Assume(length >= 0);
        int i = 0;
        while (i < length)
        {
            Prove.Invariant(i >= 0 && i <= length);
            Prove.Decreases((long)length - i);
            i += i == 0 ? 1 : StepSize();
        }
        return i == length;
    }

    static bool AtOddIndex()
    {
        Contract.Ensures(Contract.Result<bool>());
        return true;
    }

    // The invariant admits odd indices, but execution visits only even
    // ones. A successful prefix cannot justify a verdict either way.
    [Prove] static bool EvenSteps(int length)
    {
        Prove.Assume(length >= 0 && length < int.MaxValue);
        int i = 0;
        while (i < length)
        {
            Prove.Invariant(i >= 0 && i <= length + 1);
            Prove.Decreases((long)length - i);
            if (!AtOddIndex() && (i & 1) != 0) return false;
            i += 2;
        }
        return i >= length;
    }
}

static class Boundaries
{
    static int RegularCaller(int price) => Discounts.ExactDiscount(price);
    static async System.Threading.Tasks.Task<int> SendLater(int price)
    {
        await System.Threading.Tasks.Task.Yield();
        return Discounts.ExactDiscount(price);
    }

    static async System.Threading.Tasks.Task<int> SendTagged<T>(int price, T tag)
    {
        await System.Threading.Tasks.Task.Yield();
        return Discounts.ExactDiscount(price);
    }

    static int PositiveAfterAwait(int n)
    {
        Contract.Requires(n > 0);
        Contract.Ensures(Contract.Result<int>() > 0);
        return n;
    }

    [Prove]
    static async System.Threading.Tasks.Task<bool> AfterYield(int n)
    {
        await System.Threading.Tasks.Task.Yield();
        return n <= 0 || PositiveAfterAwait(n) > 0;
    }

    static bool Past(System.DateTime when, System.DateTime at) => when >= at;
    static bool Late(System.TimeSpan elapsed, System.TimeSpan limit) => elapsed > limit;
    static bool Long(string text) => text != null && text.Length > 3;

    [Prove]
    static bool AtBoundary(System.DateTime at) => Past(at, at);
}

sealed class InstanceRules
{
    public int InstanceGuarantee(int n)
    {
        Contract.Ensures(Contract.Result<int>() == n);
        return n;
    }
}
