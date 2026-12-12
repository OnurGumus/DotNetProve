// The marks dotnet-prove looks for, by name: copy this file into the project
// that holds your specs (or define the same names yourself). They do nothing
// at run time.

using System;

// A spec: a static method returning bool that must be true for every input.
[AttributeUsage(AttributeTargets.Method)]
sealed class ProveAttribute : Attribute;

// A spec that must fail: checks the checker. With a reason, the
// counterexample must be for that reason ("breaks the Requires of").
[AttributeUsage(AttributeTargets.Method)]
sealed class ProveFailsAttribute(string reason = null) : Attribute
{
    public string Reason { get; } = reason;
}

// Its span and array inputs never overlap (an API that requires that).
[AttributeUsage(AttributeTargets.Method)]
sealed class SeparateInputsAttribute : Attribute;

static class Prove
{
    // A precondition: the proof covers only inputs where c holds.
    public static void Assume(bool c) { }

    // A bound on a span's length, which a loop over it needs to unroll.
    public static void UpTo(int length, int bound) { }

    // In a recursive method's contract block: a measure that each call to
    // itself makes smaller, and never below 0, so the recursion ends.
    public static void Decreases(long measure) { }

    // A postcondition: every byte occurs as often as on entry.
    [System.Diagnostics.Conditional("CONTRACTS_FULL")]
    public static void EnsuresPermutation(byte[] a) { }
}
