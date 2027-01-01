# Nullable annotations and F# types

Use this page to look up what the prover assumes about null, and how it treats F# classes, records
and unions.

| Question | Section |
| --- | --- |
| Do I need to state that a parameter isn't null? | [Nullable annotations](#nullable-annotations) |
| How do I check an optional number or date? | [Nullable value types](#nullable-value-types) |
| Can an array contain null? | [Elements and fields](#elements-and-fields) |
| How do I set up `Prove` and contract helpers in F#? | [F# compiler and type rules](#f-compiler-and-type-rules) |
| Where do contracts go in an F# class? | [F# classes and records](#f-classes-and-records) |
| Can a union keep an invariant? | [F# union cases](#f-union-cases) |

An **invariant** here is an [object invariant](../topics/type-contracts.md#object-invariants): a rule about
an object's data that holds between calls.

## Nullable annotations

Turn nullable checking on with `<Nullable>enable</Nullable>` in the project, or `#nullable enable` in a C#
file. A type without `?` is then a promise that the value isn't null. The prover relies on that promise and also
checks that your code keeps it.

This excerpt is from the [C# tests](../../tests/csharp/Nullable.cs). `Range` is a record whose invariant is
`Lo <= Hi`:

```csharp
// No Ensures: `Range` (not `Range?`) says it isn't null.
public static Range Create(int lo, int hi)
{
    Contract.Requires(lo <= hi);
    return new Range(lo, hi);
}

// May give null: callers must check.
public static Range? TryCreate(int lo, int hi)
{
    Contract.Requires(true);
    return lo <= hi ? new Range(lo, hi) : null;
}
```

Neither method says anything about null in a contract. The return types say it: `Range` is never null, and `Range?`
may be. Here is how callers fare:

```csharp
[ProveFails("of null")] static bool MaybeNull(int a, int b) => TryCreate(a, b)!.Lo >= int.MinValue;
[Prove] static bool Checked(int a, int b) => TryCreate(a, b) is not { } i || i.Lo <= i.Hi;
[ProveFails("passes null")] static bool PassesNull(int a) => Width(null!) == a;
```

| Spec | Result |
| --- | --- |
| `MaybeNull` | Fails with `calls get_Lo of null`. With `a = 1` and `b = 0`, `TryCreate` returns null. |
| `Checked` | Proves, because it tests for null before it reads the fields. |
| `PassesNull` | Fails with `passes null to Range::Width`. `Width` takes a `Range`. |

The rules for a type such as `Interval` (C#) with nullable checking on:

| Where | What the prover does |
| --- | --- |
| A parameter typed `Interval` | Takes it as non-null. A spec needs no `Prove.Assume(x is not null)`. |
| The `Interval` result of a call that uses a contract | Takes it as non-null. A factory such as [`Create`](../topics/type-contracts.md#records-and-unions) needs no `Contract.Ensures(Contract.Result<Interval>() != null)`. |
| A call that may pass null to such a parameter | Fails with `passes null to ...`. |
| A method with a contract that may return null as `Interval` | Fails with `returns null, but its return type ... says it can't`. |
| `null!` | Counts as null in both of these checks. |
| `Interval?` | May be null. Using it without a check fails, for example with `calls get_Lo of null`. |

### Elements and fields

An array and its elements have separate annotations. This applies to
[arrays of records and sealed classes](arrays-and-spans.md).

| C# | F# | What may be null |
| --- | --- | --- |
| `Line[]` | `Line[]` | Neither the array nor its elements |
| `Line?[]` | <code>(Line &#124; null)[]</code> | Individual elements |
| `Line[]?` | <code>Line[] &#124; null</code> | The array itself |
| `Line?[]?` | <code>(Line &#124; null)[] &#124; null</code> | Both |

The prover assumes that the elements match the annotation on entry. It checks the actual contents at calls and
on normal return. This includes the original array passed in, even if a write went through another reference.

You can fill a new array one slot at a time. Passing it as `Line[]` while any slot is still null fails the
check. See the [invoice example](../topics/arrays.md#invoice-lines-as-records).

A **non-null field** that holds an object, string or array must be set by the time a constructor returns normally:

- A constructor that omits an assignment is checked even if it has no contract.
- An object initializer (`new Order { Name = "x" }`) runs after the constructor. Set these fields inside the
  constructor or at their declaration instead.
- Before the constructor passes `this` to a method with a contract, it must set the non-null fields that the method
  may rely on.
- Individual stores to the field are checked for null too.

Inherited fields count too. For example, a subclass of `System.IO.TextWriter`
inherits non-null newline fields, so its constructor gets a check even without
a contract. For the recognized CoreLib initializer, the prover follows the
base constructor and models the shared `CoreNewLine` array. Its length comes
from the runtime's newline literal. A subclass may already have changed its
characters.

`TextWriter.Null` is a single non-null writer. CoreLib constructs it before
setting the shared newline array. The prover keeps that initialization order
and follows the singleton's overrides. For example, `TextWriter.Null.WriteLine(1 / n)`
still fails for `n = 0` because the division runs before the call.
The singleton's `NewLine` matches the newline literal in the referenced
runtime, even when the host running the prover uses a different platform.

On .NET 10 the singleton's `WriteAsync`, `WriteLineAsync` and `FlushAsync`
overrides return `Task.CompletedTask`. You can check `IsCompleted`,
`IsCompletedSuccessfully`, `IsCanceled` and `IsFaulted` on that result.
This relies on the runtime getter loading the cached task. A custom
writer can return a task that is still running or has failed.

On .NET 10, `TextWriter.Null.Encoding` returns `Encoding.Unicode`, the
read-only UTF-16 little-endian encoding with code page 1200. A custom
writer can return `Encoding.UTF8` instead. For these two framework
instances, the prover checks `ReferenceEquals`, `CodePage`, `IsReadOnly`,
`IsSingleByte` and the preamble bytes.
For example, `TextWriter.Null.Encoding.GetBytes("A")` returns
`41 00` in hexadecimal. See the [UTF-16 byte rules](text-and-numbers.md#utf-16-little-endian-encoding)
and [UTF-8 length bounds](text-and-numbers.md#utf-8-and-base64url).

F# `use` and C# `using` can dispose `TextWriter.Null`. The singleton still
accepts writes afterward. For an exact writer type, the prover follows
`Close()` and `Dispose()` through the virtual `Dispose(bool)` call, including
changes made by an override. It treats the subsequent
`GC.SuppressFinalize` call as a no-op only when the writer has no finalizer
of its own or inherited from a base class.

A `TextWriter` argument can be `TextWriter.Null`, another writer, or a null
reference if the signature permits it. Two arguments can refer to the same
writer. A helper can promise the singleton with
`Contract.Ensures(ReferenceEquals(Contract.Result<TextWriter>(), TextWriter.Null))`.
The caller can then use the singleton's overrides.

A type test such as `writer is IncrementingWriter` can also identify a
sealed subclass, including inside a helper or when reading a writer field.
A factory can give callers the same information with
`Contract.Ensures(Contract.Result<TextWriter>() is IncrementingWriter)`.
The prover follows the override, including writes to the object's fields.

For an open subclass, only a sealed override fixes the implementation
for every derived type. For example, a check for `RecordingWriter` lets
the prover follow its sealed `Write(int)`. Its `WriteLine(int)` can still
be overridden.
If an argument, field or factory result is declared as `RecordingWriter`,
a further check for `IncrementingWriter` selects that override. When a
`TextWriter` and a `RecordingWriter` refer to the same object, the type
check and writes through either reference apply to both.
See the [F# writer checks](../../tests/startup-fsharp/Writers.fs) and
[C# override checks](../../tests/csharp/TextWriters.cs).

An unknown override can prevent a proof even when a known implementation
disproves the claim. For a static check with one writer object and optional
scalar or string inputs, the prover can retry with `TextWriter.Null` or
compatible classes in the checked assembly with public parameterless
constructors. It interprets the constructor and reruns the check from entry.
Several parameters can refer to that one writer. A candidate must fit
every parameter type in the alias case.
For example, the `OpenWriteLine` check fails with
`recorder = new IncrementingWriter()` and `value = 0` because this override
stores `1`. If no example refutes the claim, the call remains unresolved.

Downcasting a writer to an ordinary F# writer subclass with `:?>` works
without an explicit `--ref` to FSharp.Core. The cast keeps the same object.
A null reference throws `NullReferenceException` unless the target allows
null with `[<AllowNullLiteral>]`. An incompatible writer, including
`TextWriter.Null` when casting to a custom subclass, throws
`InvalidCastException`.

### Compiler settings

- **Annotations off.** Code compiled without annotations, or under `#nullable disable`, is called oblivious. Anything
  in it may be null.
- **F#.** F# writes the same annotations for `T | null` when `<Nullable>enable</Nullable>` is on. For examples see
  [`tests/csharp/Nullable.cs`](../../tests/csharp/Nullable.cs) and
  [`tests/fsharp/Nullable.fs`](../../tests/fsharp/Nullable.fs).
- **With `--only`.** When you select one proof, the prover includes the constructors it relies on in the same assembly.
- **Code outside the proof** can still break an annotation. It might store `null!` in a method that isn't checked, or
  share `this` before construction finishes.

## Nullable value types

An optional quantity can be missing, zero or any other valid number. This
[F# check](../../tests/fsharp/Nullable.fs) keeps all three cases in the input domain.

```fsharp
type Order = { Name: string; Count: System.Nullable<int> }

[<Prove>]
let countValue (o: Order) =
    not o.Count.HasValue || o.Count.Value = o.Count.GetValueOrDefault()
```

When `Count` is missing, the first condition is true and the code skips
`Value`. When `Count` is zero, `HasValue` is true and both reads return zero.
Reading `Value` without a guard can throw `InvalidOperationException`.
`GetValueOrDefault()` returns the underlying type's default when empty.
`GetValueOrDefault(fallback)` returns the supplied fallback instead.
For `NoOverflow`, arithmetic on either accessor's result follows the
underlying integer type and its normal promotions. Subtracting one from
a defaulted `int?` zero is valid. Subtracting one from a defaulted
`uint?` zero underflows.

Use `Nullable<T>` in fields, parameters and locals, including
[C# declarations such as `int?`](../../tests/csharp/Nullable.cs).
The underlying type can be a supported primitive number, Boolean, character,
enum, decimal, GUID, `DateTime`, `DateTimeOffset` or `TimeSpan`.
The usual [time comparison rules](fsharp.md#comparing-time-values) apply.
Custom structs and boxing a nullable value remain unsupported.

## F# compiler and type rules

F# keeps contract calls when `CONTRACTS_FULL` is defined, as C# does, because both honour `[Conditional]`. A contract
compiles to the same IL (the instructions in the DLL) in both languages, and the prover reads them the same way.

**Which F# values may be null:**

| F# type | May be null? |
| --- | --- |
| A parameter that is an ordinary record, union or class | No |
| `int[]`, with nullable checking on | No |
| <code>int[] &#124; null</code>, with nullable checking on | Yes |
| An array, without nullable annotations | Yes |
| A class marked `[<AllowNullLiteral>]`, without nullable annotations | Yes |

See also [array element nullability](../topics/arrays.md#invoice-lines-as-records).

**The `Prove` type.** Copy [`annotations/Prove.fs`](../../annotations/Prove.fs) as it is:

- `Prove` must stay in the global namespace. The prover finds `Prove.Assume` by that name, so the type can't sit inside
  a module or namespace.
- `Prove.Assume` must keep `[<MethodImpl(MethodImplOptions.NoInlining)>]`. The F# compiler inlines an empty method, and
  then the call that the prover looks for is gone.

**Your own contract helpers.** If you wrap `Contract.Requires`, for example as
`let inline requires c = Contract.Requires c`:

- Keep the helper `inline`. The `Contract` call then lands in the caller, where `CONTRACTS_FULL` decides whether it
  stays. `requires (n > 0)` then counts as the caller's own precondition, because the wrapper only passes the condition
  on.
- Put the helpers in a separate library. A helper is still compiled as a method with a `Requires` of its own, and in the
  specs assembly the prover would try to prove it.
- Give each wrapper a name that nothing else in the program uses, and call it as `requires (condition)`. Otherwise the
  proof can become [conditional](../topics/assumptions.md#copied-f-helpers) on that precondition.

### Small helpers with contracts

An F# Release build can copy a small helper into its caller, which is called inlining. A copied `Contract.Requires`, or a
leading guard such as `ThrowIfNegative`, is still something the caller must establish:

```fsharp
open System.Diagnostics.Contracts

let positive (n: int) =
    Contract.Requires((n > 0))
    n

[<Prove>]
let anyNumber n = positive n > 0
```

```text
FAIL anyNumber (nint 64): breaks a Requires inlined from a helper at Orders::anyNumber IL_0004 when n = 0 (0x0)
```

State `Contract.Requires((n > 0))` in the spec if the claim only covers positive numbers.

A copied `Contract.Ensures` adds nothing to the caller's contract. DotNetProve finds copies by reading the compiled
source, as it does for [a copied `Assume`](../topics/assumptions.md#copied-f-helpers).

### F# classes and records

Contracts and invariants work with primary and explicit constructors. In a primary constructor, put the contract in a
`do` line at the top. This excerpt is from [Account.fs](../../tests/fsharp/Account.fs):

```fsharp no-check reason="Excerpt from tests/fsharp/Account.fs"
type Account(limit: int) =
    do Contract.Requires(limit >= 0)
    let mutable balance = 0

    [<ContractInvariantMethod>]
    member private this.ObjectInvariant() =
        Contract.Invariant(balance >= 0)
        Contract.Invariant(balance <= limit)

    member this.Balance = balance
    member this.Limit = limit

    member this.Deposit(amount: int) =
        Contract.Requires(amount > 0 && amount <= limit - balance)
        // Double parentheses: F# reads `f(x = y)` as a named argument x.
        Contract.Ensures((balance = Contract.OldValue(balance) + amount))
        balance <- balance + amount
```

- **Constructor arguments.** The compiler copies some arguments straight into fields of the new object. The prover runs
  those copies once, on entry. Postconditions see any changes the body made.
- **Computed fields.** Put a field initializer that computes something, such as `let value = initial + 1`, after the
  contract block.
- **Double parentheses.** Inside `Contract.Ensures(...)` write `((a = b))`. F# reads `f(a = b)` as a named argument `a`.

**Records with an invariant** use a private representation and a creator that checks the values
([`tests/fsharp/Records.fs`](../../tests/fsharp/Records.fs)):

```fsharp
open System.Diagnostics.Contracts

type Range =
    private { lo: int; hi: int }
    [<ContractInvariantMethod>]
    member private r.ObjectInvariant() = Contract.Invariant(r.lo <= r.hi)
    static member Create(lo: int, hi: int) =
        Contract.Requires(lo <= hi)
        { lo = lo; hi = hi }
```

- `Create` needs no `Ensures` about null. A record that F# code returns through a contract is taken as not null, the
  same rule as for F# inputs. The method is checked for it, so one that returns `Unchecked.defaultof<Range>` is reported.
- A public record, `{ Lo: int; Hi: int }`, can't keep an invariant. Anyone can write `{ Lo = 1; Hi = 0 }`.

### F# union cases

Each union case is a class in a closed hierarchy, meaning that no other cases can exist. The prover handles a `match` case
by case, with the fields of the case as inputs:

```fsharp
type Shape =
    | Square of side: int
    | Rect of w: int * h: int

let area s = match s with Square a -> a * a | Rect (w, h) -> w * h

[<ProveFails("returns false")>]          // a big Rect overflows w * h
let anyAreaNonNegative (s: Shape) =
    match s with
    | Square a -> Prove.Assume(a >= 0 && a <= 46340)
    | Rect (w, h) -> Prove.Assume(w >= 0 && h >= 0)
    area s >= 0
```

The spec assumes sensible sides and still fails, as `ProveFails` expects. A square's side is limited to 46340, because
46340 × 46340 fits in an `int`. The sides of a `Rect` have no upper limit. The prover finds `Rect` with `w = 16416` and
`h = 131072`, whose product wraps around to a negative number.

#### Unions with an invariant

A union can have an invariant when its cases are private. Write it as a member that matches on `this`. From
[`tests/fsharp/Unions.fs`](../../tests/fsharp/Unions.fs):

```fsharp no-check reason="Excerpt from tests/fsharp/Unions.fs"
type Temp =
    private
    | Celsius of c: int
    | Kelvin of k: int
    | Unknown
    [<ContractInvariantMethod>]
    member private t.ObjectInvariant() =
        Contract.Invariant(
            match t with
            | Celsius c -> c >= -273
            | Kelvin k -> k >= 0
            | Unknown -> true)

    static member FromKelvin(k: int) =
        Contract.Requires(k >= 0)
        Kelvin k

    // Forgets the Requires.
    [<ProveFails("new Kelvin breaks its invariant")>]
    static member FromKelvinUnchecked(k: int) = Kelvin k
```

The prover checks a case where it is made, here at `Kelvin k`. `FromKelvin` passes because of its `Requires`.
`FromKelvinUnchecked` fails with `new Kelvin breaks its invariant`. In return, a union that arrives as an input or as
`this` is one of the cases and satisfies the invariant.

With public cases, any code can make `Kelvin -5`, whether it is proved or not. Each `NewX` (the method that F# compiles
for a case named `X`) is reported as breaking the invariant, and nothing takes the invariant on trust. See
[`tests/broken-fsharp/Records.fs`](../../tests/broken-fsharp/Records.fs).

#### Where a checked object is made

You can skip the table unless you make such cases inside closures, iterators or static constructors. It covers both
F# union cases and other objects with an invariant. Do read the list of unions with weaker guarantees at the end of this
section.

| Code that makes the object | What the prover does |
| --- | --- |
| A lambda, a closure or a method made into a function | Proves it on its own, because any code may call it. |
| A function made of `NewX` itself, `let make : int -> Temp = Kelvin` | Reports it. |
| A C# lambda or local function that captures values | Reports it as skipped. |
| An iterator or an async method | Reports it as skipped. |
| A static constructor | Proves it. |
| A virtual method, including an explicit interface implementation | Proves it. |

- **Why some are skipped.** Checked alone, such a body would lose what the surrounding method knew, and the captured
  values could be anything. Call a factory with a contract from it instead.
- **F# closures that capture values.** F# often compiles one into a single method that takes the captured values first.
  That is proved like any other method.

These unions get weaker guarantees:

- **A case without fields that breaks the invariant** makes every spec that reaches the union skipped.
- **A `[<Struct>]` union.** Its invariant is neither checked nor taken on trust, because `default` makes a case that no
  code checked.
- **Assemblies named in `[InternalsVisibleTo]`.** If the assembly that defines the cases names another assembly there, that
  one can make cases too. Only the code of the specs assembly is proved, so with any such friend the invariant is never
  taken on trust.

#### Objects that skip their constructor

An invariant, the value of a `readonly` field and a singleton case (the one shared object for a case without fields) all
assume that every object came from a `new` that returned. These objects are outside what is checked:

- objects made without a constructor, by `RuntimeHelpers.GetUninitializedObject` or by serializers that set `readonly`
  fields by reflection
- objects seen before their constructor finished, for example when a constructor passes `this` out before it sets a
  `readonly` field

Some private methods run on a finished object: a lambda's body on the type, a method made into a function, or an explicit
interface implementation. The prover lets them rely on the invariant of `this` only when `this` doesn't leave the type's
constructors. That means the constructors don't:

- store `this` in any field, a static, an array or a local
- pass it to any method, or capture it in a delegate
- call a virtual method or another assembly's code on it
- return it from a helper they call
