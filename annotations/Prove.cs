// The marks dotnet-prove looks for, by name: copy this file into the project
// that holds your specs (or define the same names yourself). Only the concurrency
// markers throw at run time.

using System;
using System.Threading.Tasks;

/// <summary>Checks a specification for every allowed input. A Boolean result must be true.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class ProveAttribute : Attribute;

/// <summary>Checks that exactly one Prove.Rule matches each allowed input and every row can match.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class DecisionTableAttribute : Attribute;

/// <summary>Checks a rule for every possible sequence of commands.</summary>
/// <remarks>
/// The first argument names the function that applies one command.
/// The second names the starting state or the function that creates it.
/// If you name a command in the third argument, the spec also receives
/// a Boolean that tells it whether that command has occurred.
/// </remarks>
[AttributeUsage(AttributeTargets.Method)]
sealed class StateMachineAttribute : Attribute
{
    public StateMachineAttribute(string transition, string initial) { }
    public StateMachineAttribute(string transition, string initial, string observed) { }
}

/// <summary>Strengthens a StateMachine proof with a checked state predicate.</summary>
/// <remarks>Name a pure static bool method taking the state in the same type.
/// The prover checks every named predicate initially and after each step.</remarks>
[AttributeUsage(AttributeTargets.Method, AllowMultiple = true)]
sealed class InvariantAttribute : Attribute
{
    public InvariantAttribute(string predicate) { }
}

/// <summary>Checks a Boolean spec across all modeled interleavings of two to four workers.</summary>
/// <remarks>Use optional int or bool inputs, leading Prove.Assume calls and one
/// Prove.Concurrent or Prove.ConcurrentAsync call. Assumes sequential consistency.</remarks>
[AttributeUsage(AttributeTargets.Method)]
sealed class ConcurrentProveAttribute : Attribute;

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

/// <summary>Checks that no modeled exception escapes on any allowed input.</summary>
[AttributeUsage(AttributeTargets.Method | AttributeTargets.Constructor)]
sealed class NoThrowAttribute : Attribute;

/// <summary>Checks that every allowed input throws exactly the specified exception type.</summary>
[AttributeUsage(AttributeTargets.Method | AttributeTargets.Constructor)]
sealed class MustThrowAttribute : Attribute
{
    public MustThrowAttribute(Type exceptionType) { }
}

/// <summary>Allows normal returns and the listed exact exception types. Repeat to allow more types.</summary>
[AttributeUsage(AttributeTargets.Method | AttributeTargets.Constructor, AllowMultiple = true)]
sealed class ThrowsAttribute : Attribute
{
    public ThrowsAttribute(Type exceptionType) { }
}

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

/// <summary>Checks ownership transfers and borrows in this method and its direct helpers.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class CheckOwnershipAttribute : Attribute;

/// <summary>Moves ownership into a parameter, into an instance field or back to the caller.</summary>
[AttributeUsage(AttributeTargets.Parameter | AttributeTargets.ReturnValue | AttributeTargets.Field)]
sealed class OwnedAttribute : Attribute;

/// <summary>Each queue or stack entry owns its mutable graph, disjoint from all other entries and the container.</summary>
[AttributeUsage(AttributeTargets.Parameter)]
sealed class OwnedElementsAttribute : Attribute;

/// <summary>Lends exclusive write access to a reference or span. The callee cannot take ownership.</summary>
[AttributeUsage(AttributeTargets.Parameter)]
sealed class BorrowedMutAttribute : Attribute;

/// <summary>Lends read access to a reference or span for the call and any declared return borrow.</summary>
[AttributeUsage(AttributeTargets.Parameter)]
sealed class BorrowedAttribute : Attribute;

/// <summary>Ties a shared reference or read-only span to the named input sources.</summary>
[AttributeUsage(AttributeTargets.ReturnValue)]
sealed class BorrowedFromAttribute(params string[] sources) : Attribute
{
    public string[] Sources { get; } = sources;
}

/// <summary>Returns an exclusive loan from a named mutable input, its owned field or a slice of an array or span.</summary>
[AttributeUsage(AttributeTargets.ReturnValue)]
sealed class BorrowedMutFromAttribute(params string[] sources) : Attribute
{
    public string[] Sources { get; } = sources;
}

/// <summary>Checks that references from a ZeroCSharp object scope stay within its lifetime.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class NoEscapeAttribute : Attribute;

/// <summary>Marks assumptions and proof obligations for DotNetProve. The concurrency markers throw at runtime.</summary>
static class Prove
{
    /// <summary>Declares a named decision table row. Exactly one row must match each input.</summary>
    public static void Rule(string name, bool matches) { }

    // Proof markers only. Never run the workers as a sequential fallback.
    public static (T, U) Concurrent<T, U>(Func<T> first, Func<U> second) =>
        throw new NotSupportedException("Prove.Concurrent is a proof marker");

    public static void Concurrent(Action first, Action second) =>
        throw new NotSupportedException("Prove.Concurrent is a proof marker");

    public static (T, U, V) Concurrent<T, U, V>(Func<T> first, Func<U> second, Func<V> third) =>
        throw new NotSupportedException("Prove.Concurrent is a proof marker");

    public static void Concurrent(Action first, Action second, Action third) =>
        throw new NotSupportedException("Prove.Concurrent is a proof marker");

    public static (T, U, V, W) Concurrent<T, U, V, W>(Func<T> first, Func<U> second, Func<V> third, Func<W> fourth) =>
        throw new NotSupportedException("Prove.Concurrent is a proof marker");

    public static void Concurrent(Action first, Action second, Action third, Action fourth) =>
        throw new NotSupportedException("Prove.Concurrent is a proof marker");

    // The proof joins the tasks and returns their results in argument order.
    public static (T, U) ConcurrentAsync<T, U>(Func<Task<T>> first, Func<Task<U>> second) =>
        throw new NotSupportedException("Prove.ConcurrentAsync is a proof marker");

    public static void ConcurrentAsync(Func<Task> first, Func<Task> second) =>
        throw new NotSupportedException("Prove.ConcurrentAsync is a proof marker");

    public static (T, U, V) ConcurrentAsync<T, U, V>(Func<Task<T>> first, Func<Task<U>> second, Func<Task<V>> third) =>
        throw new NotSupportedException("Prove.ConcurrentAsync is a proof marker");

    public static void ConcurrentAsync(Func<Task> first, Func<Task> second, Func<Task> third) =>
        throw new NotSupportedException("Prove.ConcurrentAsync is a proof marker");

    public static (T, U, V, W) ConcurrentAsync<T, U, V, W>(Func<Task<T>> first, Func<Task<U>> second, Func<Task<V>> third, Func<Task<W>> fourth) =>
        throw new NotSupportedException("Prove.ConcurrentAsync is a proof marker");

    public static void ConcurrentAsync(Func<Task> first, Func<Task> second, Func<Task> third, Func<Task> fourth) =>
        throw new NotSupportedException("Prove.ConcurrentAsync is a proof marker");

    /// <summary>DotNetProve considers only paths where this condition is true.</summary>
    /// <remarks>If the assumption appears in the contract block, callers must establish it.</remarks>
    public static void Assume(bool c) { }

    /// <summary>Limits the proof to inputs where <paramref name="length"/> is at most <paramref name="bound"/>.</summary>
    /// <remarks>
    /// Use a nonnegative constant bound to unroll a loop. The result says nothing about longer inputs.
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

    /// <summary>Allows a method or loop to write to a range of array elements.</summary>
    /// <remarks>
    /// The range includes <c>fromInclusive</c> and excludes <c>toExclusive</c>.
    /// Equal bounds permit no writes. Define <c>CONTRACTS_FULL</c> to retain this call.
    /// </remarks>
    [System.Diagnostics.Conditional("CONTRACTS_FULL")]
    public static void Modifies<T>(T[] array, int fromInclusive, int toExclusive) { }

    /// <summary>Each byte value must occur just as often in the array after the call as before it.</summary>
    /// <remarks>
    /// The check covers the whole array. Define <c>CONTRACTS_FULL</c> to retain this call.
    /// </remarks>
    [System.Diagnostics.Conditional("CONTRACTS_FULL")]
    public static void EnsuresPermutation(byte[] a) { }
}

/// <summary>Requires the supplied dictionary or set to use the default key comparer.</summary>
[AttributeUsage(AttributeTargets.Parameter)]
sealed class DefaultComparerAttribute : Attribute;
