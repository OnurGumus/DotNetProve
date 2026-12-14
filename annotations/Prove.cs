// The marks dotnet-prove looks for, by name: copy this file into the project
// that holds your specs (or define the same names yourself). They do nothing
// at run time.

using System;

/// <summary>Checks a specification for every allowed input. A Boolean result must be true.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class ProveAttribute : Attribute;

/// <summary>Checks that exactly one Prove.Rule matches each allowed input and every row can match.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class DecisionTableAttribute : Attribute;

/// <summary>Checks an invariant or transition from a named initial state.</summary>
/// <remarks>
/// Use an enum member, a fieldless F# union case, or the name of a pure
/// zero-argument function returning an immutable F# record. Command cases may
/// carry one bool, uint64, enum or fieldless union. Record fields and command
/// payloads of type uint64 range over every ID. "Approve(Manager)" watches one value.
/// A third name tracks whether that command has occurred in the history.
/// </remarks>
[AttributeUsage(AttributeTargets.Method)]
sealed class StateMachineAttribute : Attribute
{
    public StateMachineAttribute(string transition, string initial) { }
    public StateMachineAttribute(string transition, string initial, string observed) { }
}

#nullable enable annotations
/// <summary>Expects a counterexample. To expect a skip, prefix the reason with <c>skipped:</c> and a space.</summary>
[AttributeUsage(AttributeTargets.Method | AttributeTargets.Constructor)]
sealed class ProveFailsAttribute(string? reason = null) : Attribute
{
    /// <summary>Text the expected diagnostic must contain, or null to accept any counterexample.</summary>
    public string? Reason { get; } = reason;
}
#nullable restore annotations

/// <summary>Requires separate storage for span and array inputs.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class SeparateInputsAttribute : Attribute;

/// <summary>Checks that no allowed input reaches an allocation.</summary>
[AttributeUsage(AttributeTargets.Method | AttributeTargets.Constructor)]
sealed class NoAllocAttribute : Attribute;

/// <summary>Check integer arithmetic for wraparound, even in unchecked builds.</summary>
[AttributeUsage(AttributeTargets.Method | AttributeTargets.Constructor)]
sealed class NoOverflowAttribute : Attribute;

/// <summary>The same arguments give the same result across changes to mutable static fields.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class DeterministicAttribute : Attribute;

#nullable disable annotations
/// <summary>Compare two pure static integer functions in the same type.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class EquivalentToAttribute(string reference) : Attribute
{
    public string Reference { get; } = reference;
}
#nullable restore annotations

/// <summary>Checks that references from a ZeroCSharp object scope stay within its lifetime.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class NoEscapeAttribute : Attribute;

/// <summary>Marks assumptions and proof obligations for DotNetProve. These methods perform no runtime checks.</summary>
static class Prove
{
    /// <summary>Declares a named decision table row. Exactly one row must match each input.</summary>
    public static void Rule(string name, bool matches) { }

    /// <summary>Restricts the proof to paths where <paramref name="c"/> holds.</summary>
    /// <remarks>
    /// The prover takes this condition as true when checking the current method.
    /// If it appears in the method's contract block, checked callers must establish it.
    /// </remarks>
    public static void Assume(bool c) { }

    /// <summary>Limits the proof to inputs where <paramref name="length"/> is at most <paramref name="bound"/>.</summary>
    /// <remarks>
    /// Use this bound to unroll a loop. The result says nothing about longer inputs.
    /// </remarks>
    public static void UpTo(int length, int bound) { }

    /// <summary>States a condition that must hold before each loop test, including the final test.</summary>
    /// <remarks>
    /// Put invariants first in the loop body, followed by <c>Prove.Decreases</c>.
    /// </remarks>
    public static void Invariant(bool condition) { }

    /// <summary>Gives a termination measure for recursion or a loop.</summary>
    /// <remarks>
    /// Use a nonnegative value that strictly decreases on each recursive call or return to the loop test.
    /// </remarks>
    public static void Decreases(long measure) { }

    /// <summary>Permits a method or loop to write elements of <paramref name="array"/> in the specified range.</summary>
    /// <remarks>
    /// The range includes <paramref name="fromInclusive"/> and excludes <paramref name="toExclusive"/>.
    /// Equal bounds permit no writes. Define <c>CONTRACTS_FULL</c> to retain this call.
    /// </remarks>
    [System.Diagnostics.Conditional("CONTRACTS_FULL")]
    public static void Modifies<T>(T[] array, int fromInclusive, int toExclusive) { }

    /// <summary>Requires every byte value to occur as often in <paramref name="a"/> on return as it did on entry.</summary>
    /// <remarks>
    /// The check covers the whole array. Define <c>CONTRACTS_FULL</c> to retain this call.
    /// </remarks>
    [System.Diagnostics.Conditional("CONTRACTS_FULL")]
    public static void EnsuresPermutation(byte[] a) { }
}

/// <summary>Requires the supplied dictionary or set to use the default key comparer.</summary>
[AttributeUsage(AttributeTargets.Parameter)]
sealed class DefaultComparerAttribute : Attribute;
