using System;

// Date and time arithmetic, which depends only on the ticks.
static class FrameworkTime
{
    const long Last = 3155378975999999999;

    sealed class Clock { public TimeSpan Value; }

    static void ResetClock(Clock clock)
    {
        System.Diagnostics.Contracts.Contract.Requires(clock != null);
        System.Diagnostics.Contracts.Contract.Ensures(clock.Value.Ticks == 42);
        clock.Value = new TimeSpan(42);
    }

    [ProveFails("returns false")] static bool ResetKeepsTicks()
    {
        var clock = new Clock { Value = new TimeSpan(1) };
        ResetClock(clock);
        return clock.Value.Ticks == 1;
    }

    [Prove] static bool Difference(DateTime a, DateTime b) => (a - b).Ticks == a.Ticks - b.Ticks && a - b == a.Subtract(b) && b + (a - b) == a;
    [ProveFails("makes a date out of range")] static bool PastTheLastDate(DateTime a, TimeSpan t) => a + t == a.Add(t);
    [Prove] static bool NextDay(DateTime a)
    {
        Prove.Assume(a.Ticks <= Last - TimeSpan.TicksPerDay);
        return a.AddDays(1) > a && a.AddDays(1) - a == TimeSpan.FromDays(1) && a.AddDays(0.5) == a.AddHours(12);
    }
    [Prove] static bool Days(DateTime a, int n)
    {
        Prove.Assume(a.Ticks < Last / 2 && n >= 0 && n <= 1000);
        return a.AddDays(n) - a == TimeSpan.FromDays(n) && a.AddHours(24 * n) == a.AddDays(n);
    }
    [Prove] static bool Caught(DateTime a)
    {
        try { return a.AddDays(1) > a; }
        catch (ArgumentOutOfRangeException) { return a.Ticks > Last - TimeSpan.TicksPerDay; }
    }
    [NoThrow, ProveFails("makes a date out of range")] static bool MayThrow(DateTime a) => a.AddTicks(1) > a;

    [Prove] static bool Units() => TimeSpan.FromMinutes(5).Ticks == 5 * 600000000L && TimeSpan.FromSeconds(1.5).Ticks == 15000000
        && new TimeSpan(1, 2, 3) == TimeSpan.FromSeconds(3723);
    [Prove] static bool Minutes(int m) => TimeSpan.FromMinutes(m).Ticks == m * 600000000L && TimeSpan.FromMinutes((double)m).Ticks == m * 600000000L;
    [ProveFails("makes a TimeSpan from NaN")] static bool NotANumber(double d)
    {
        Prove.Assume(!(d >= 0) && !(d < 0));
        return TimeSpan.FromSeconds(d) == TimeSpan.Zero;
    }
    [ProveFails("overflows a TimeSpan")] static bool Overflow(TimeSpan a, TimeSpan b) => a + b == b + a;
    [Prove] static bool Sum(TimeSpan a, TimeSpan b)
    {
        Prove.Assume(a >= TimeSpan.Zero && b >= TimeSpan.Zero && a.Ticks < Last && b.Ticks < Last);
        return a + b - b == a && a + b >= a;
    }
    [ProveFails("negates TimeSpan.MinValue")] static bool Negate(TimeSpan a) => a.Duration() >= TimeSpan.Zero;

    // Since .NET 9, NaN adds nothing to a date.
    [Prove] static bool AddNotANumber(DateTime a, double d) => !double.IsNaN(d) || a.AddDays(d) == a && a.AddHours(double.NaN) == a;

    // A whole session, from a computed number of minutes.
    [Prove] static bool Expires(DateTime created, DateTime now, int minutes)
    {
        Prove.Assume(minutes > 0 && minutes <= 1440 && created.Ticks < Last / 2);
        return now < created.AddMinutes(minutes) || now > created;
    }
    [Prove] static bool Idle(DateTime last, DateTime now) => !((now - last).TotalMinutes > 30) || now > last;
    [Prove] static bool Sign(TimeSpan a) => a.TotalSeconds >= 0 == a >= TimeSpan.Zero;

    [Prove] static bool HourOfDay(DateTime a) => a.Hour >= 0 && a.Hour < 24;
    [Prove] static bool Weekday(DateTime a) => (int)a.DayOfWeek < 7;
    [Prove] static bool DateAndTime(DateTime a) => a.Date <= a && a.Date + a.TimeOfDay == a;
    [Prove] static bool DateTicksRoundTrip(long ticks)
    {
        Prove.Assume(ticks >= 0 && ticks <= Last);
        return new DateTime(ticks).Ticks == ticks;
    }
    [Prove] static bool DayParts(DateTime a) =>
        a.TimeOfDay.Ticks == a.Ticks % TimeSpan.TicksPerDay &&
        (int)a.DayOfWeek == (a.Ticks / TimeSpan.TicksPerDay + 1) % 7;
    [Prove] static bool DateOrder(DateTime a, DateTime b) => a > b || a.Date <= b.Date;
    [Prove] static bool UnsignedDays(DateTime a, DateTime b) =>
        ((ulong)a.Ticks / TimeSpan.TicksPerDay < (ulong)b.Ticks / TimeSpan.TicksPerDay) == (a.Date < b.Date);
    [Prove] static bool UnsignedTime(DateTime a) =>
        (ulong)a.TimeOfDay.Ticks == (ulong)a.Ticks % TimeSpan.TicksPerDay;
    [Prove] static bool UnsignedDate(DateTime a) =>
        (ulong)a.Date.Ticks == (ulong)a.Ticks - (ulong)a.Ticks % TimeSpan.TicksPerDay;
    [Prove] static bool UnsignedWeekday(DateTime a) =>
        (ulong)a.DayOfWeek == ((ulong)a.Ticks / TimeSpan.TicksPerDay + 1) % 7;
    [Prove] static bool Calendar() => new DateTime(2024, 2, 29).AddDays(1) == new DateTime(2024, 3, 1) && new DateTime(2026, 12, 23).DayOfWeek == DayOfWeek.Wednesday;
    [ProveFails("makes a date out of range")] static bool NoSuchDate() => new DateTime(2023, 2, 29) > DateTime.MinValue;
    [Prove] static bool Constructed(int h)
    {
        Prove.Assume(h >= 0 && h <= 100);
        TimeSpan t = new TimeSpan(h, 0, 0);
        return t == TimeSpan.FromHours(h);
    }
    [Prove] static bool Offsets(DateTimeOffset a, DateTimeOffset b) => a > b == a - b > TimeSpan.Zero && a.UtcDateTime.Ticks == a.UtcTicks;

    // Two divisions by the same constant, compared.
    static long Minute(DateTimeOffset a) => a.UtcTicks / TimeSpan.TicksPerMinute;
    static long WithoutSeconds(DateTimeOffset a) => a.UtcTicks - a.UtcTicks % TimeSpan.TicksPerMinute;
    [Prove] static bool TrimOrder(DateTimeOffset a, DateTimeOffset b) =>
        a > b || WithoutSeconds(a) <= WithoutSeconds(b);
    [Prove] static bool LaterMinute(DateTimeOffset a, DateTimeOffset b) => Minute(a) < Minute(b) == WithoutSeconds(a) < WithoutSeconds(b);
    [Prove] static bool LaterMinuteIsLater(DateTimeOffset a, DateTimeOffset b) => Minute(a) >= Minute(b) || a < b;
    [Prove] static bool SignedQuotients(long a, long b) => a > b || a / 600000000 <= b / 600000000;
    [Prove] static bool UnsignedQuotients(ulong a, ulong b) => a > b || a / 600000000 <= b / 600000000;
    [ProveFails("returns false")] static bool SameMinute(DateTimeOffset a, DateTimeOffset b) => a >= b || Minute(a) < Minute(b);
    [ProveFails("returns false")] static bool StrictQuotients(long a, long b) => a >= b || a / 600000000 < b / 600000000;
    // No fact is stated about a value that depends on a quantifier's index.
    [Prove] static bool QuotientsInScan(int[] a) => a == null ||
        System.Diagnostics.Contracts.Contract.ForAll(0, a.Length, i => i / 1000 >= 0 && a[i] / 1000 <= 2147483 && a[i] % 1000 < 1000);
}
