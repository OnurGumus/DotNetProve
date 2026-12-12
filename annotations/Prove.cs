// The marks dotnet-prove looks for, by name: copy this file into the project
// that holds your specs (or define the same names yourself). They do nothing
// at run time.

using System;

// A spec: a static method returning bool that must be true for every input.
[AttributeUsage(AttributeTargets.Method)]
sealed class ProveAttribute : Attribute;

// A spec that must fail: checks the checker. With a reason, the
// counterexample must be for that reason ("breaks the Requires of").
#nullable enable annotations
[AttributeUsage(AttributeTargets.Method | AttributeTargets.Constructor)]
sealed class ProveFailsAttribute(string? reason = null) : Attribute
{
    public string? Reason { get; } = reason;
}
#nullable restore annotations

// Its span and array inputs never overlap, nor are one array (an API that
// requires that).
[AttributeUsage(AttributeTargets.Method)]
sealed class SeparateInputsAttribute : Attribute;

// Prove that no allowed input reaches an allocation.
[AttributeUsage(AttributeTargets.Method | AttributeTargets.Constructor)]
sealed class NoAllocAttribute : Attribute;

static class Prove
{
    // A precondition: the proof covers only inputs where c holds.
    public static void Assume(bool c) { }

    // A bound on a span's length, which a loop over it needs to unroll.
    public static void UpTo(int length, int bound) { }

    // At the start of a while or for body, followed by Decreases.
    public static void Invariant(bool condition) { }

    // A decreasing measure for a recursive method or an annotated loop.
    public static void Decreases(long measure) { }

    // Permit writes to [fromInclusive, toExclusive) in a method or loop.
    [System.Diagnostics.Conditional("CONTRACTS_FULL")]
    public static void Modifies<T>(T[] array, int fromInclusive, int toExclusive) { }

    // A postcondition: every byte occurs as often as on entry.
    [System.Diagnostics.Conditional("CONTRACTS_FULL")]
    public static void EnsuresPermutation(byte[] a) { }
}

// The caller supplies a Dictionary or HashSet using the default key comparer.
[AttributeUsage(AttributeTargets.Parameter)]
sealed class DefaultComparerAttribute : Attribute;
