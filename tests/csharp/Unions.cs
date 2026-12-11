// Closed hierarchies and unions, C#'s: a closed class is derived from only
// in its own assembly, and a union holds one of its cases.

using System;
using System.Diagnostics.Contracts;

closed class Token { }
sealed class Num : Token { public int V; }
sealed class Plus : Token { public int A, B; }

// Public, with a protected constructor: `closed` is what keeps other
// assemblies from deriving from it.
public closed class Reading { }
public sealed class Celsius : Reading { public int Degrees; }
public sealed class Missing : Reading { }

record struct Ok(int Value);
record struct Err(int Code);
union Outcome(Ok, Err);

// Cases that are classes, one of them a closed hierarchy.
sealed class Cash { public int Cents; }
union Payment(Cash, Token);

// An object passed in was made by a constructor: a readonly field holds
// what one stores. An init accessor can store another value.
sealed class Badge
{
    public readonly int Level;
    public Badge() => Level = 1;
}

sealed class Label
{
    public int Level { get; init; } = 1;
    public static Label Gold() => new() { Level = 7 };
}

sealed class Holder
{
    public Badge Badge;
    public Label Label;
}

static class Unions
{
    [Prove]
    static bool BadgeIsLevelOne(Holder h) => h?.Badge is null || h.Badge.Level == 1;

    [ProveFails("returns false")]
    static bool LabelIsLevelOne(Holder h) => h?.Label is null || h.Label.Level == 1;

    [Prove]
    static bool SumOfTwos(Token t)
    {
        if (t is null || t is Plus { A: not 2 } or Plus { B: not 2 } || t is Num)
            return true;
        int v = t switch { Num n => n.V, Plus p => p.A + p.B };
        return v == 4;
    }

    [Prove]
    static bool EveryReading(Reading r) => r is null or Celsius or Missing;

    [Prove]
    static bool CodeOf(Outcome o)
    {
        int v = o switch { Ok k => k.Value, Err e => -e.Code, null => 0 };
        return o.Value is not Err { Code: 5 } || v == -5;
    }

    // The case a union is made with is the one it holds.
    [Prove]
    static bool MadeWithOk(int x) => new Outcome(new Ok(x)) switch { Ok k => k.Value == x, _ => false };

    // A union holds one of its cases, or nothing (default).
    [Prove]
    static bool OneOfItsCases(Outcome o) => o.Value is null or Ok or Err;

    [ProveFails("returns false")]
    static bool AlwaysOk(Outcome o) => o.Value is null or Ok;

    // Unboxing as the other case fails.
    [ProveFails("unboxes")]
    static bool ForceErr(Outcome o) => o.Value is null || ((Err)o.Value).Code == ((Err)o.Value).Code;

    [Prove]
    static bool DefaultHoldsNothing() => default(Outcome).Value is null;

    [Prove]
    static bool PaymentCases(Payment p) => p.Value is null or Cash or Num or Plus;

    [Prove]
    static bool CashKept(int c)
    {
        var p = new Payment(new Cash { Cents = c });
        return p.Value is Cash { Cents: var k } && k == c;
    }
}
