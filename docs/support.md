# Supported code and limitations

DotNetProve understands a large part of C#, F# and the .NET library, but not all
of it. When a check reaches something it doesn't understand, it says `skipped`
and names what stopped it. A skipped spec counts as a failure, so a gap never
looks like a proof.

Use this page to find out whether your code is covered. If a check was skipped,
look for the type or method named in the report.

| I need to check | Where to look |
| --- | --- |
| What a call can change | [Ownership](how-to/check-ownership.md), [immutable data](reference/objects.md#preserving-immutable-data-across-calls), [field writes](reference/objects.md#inferring-field-writes-across-calls) |
| Which objects can be shared | [Objects](reference/objects.md), [borrowed results](reference/objects.md#fresh-and-borrowed-results), [object limits](reference/objects.md#following-object-references) |
| Arrays and spans | [Supported operations](reference/arrays-and-spans.md), [array loans](topics/ownership-transfers.md#borrow-array-elements-and-slices), [returned spans](topics/ownership-transfers.md#return-a-span-tied-to-an-array), [span arguments](how-to/borrow-spans.md) |
| Other collections | [Lists](reference/collections.md#lists), [dictionaries, maps and sets](reference/collections.md#dictionaries-maps-and-sets), [immutable collections](reference/collections.md#immutable-collections) |
| Linked lists and trees | [Supported shapes and operations](reference/linked-structures.md) |
| F# data and functions | [Functions](reference/fsharp.md#f-functions-and-computation-expressions), [lists, options and results](reference/fsharp-lists.md), [active patterns and Choice](reference/fsharp.md#f-active-patterns-and-choice) |
| Text and numbers | [Strings](reference/text-and-numbers.md#strings), [floating point and decimal](reference/text-and-numbers.md#floating-point-and-decimal) |
| Dates and durations | [Comparing](reference/fsharp.md#comparing-time-values) and [calculating](reference/fsharp.md#calculating-with-time-values) |
| Null checks and F# types | [Types and nullability](reference/types-and-nullability.md) |
| Threads and `async` | [What a concurrency proof covers](concurrency.md#what-the-proof-covers) |
| Console output, static fields, intrinsics | [Other limits](#other-limits) |

## How proofs work

DotNetProve reads compiled IL, the instructions a .NET compiler writes into a
DLL. It runs a spec on symbolic inputs, which stand for any value, and turns each
path into formulas for the solver [Z3](https://github.com/Z3Prover/z3).

When a spec calls another method, DotNetProve either follows the call into its
code or uses its verified contract. It can follow methods from your project and
from `System.Private.CoreLib`, the core .NET library.

Arithmetic follows .NET, including integer overflow, `MinValue / -1` and shifts.
Floating-point and decimal operations have their own rounding rules.

### One thread or several

Ordinary proofs assume that nothing else runs at the same time. For concurrent
code, use [`ConcurrentProve`](concurrency.md):

- It checks two to four calls, for every allowed combination of `int` and `bool`
  inputs, with a limit on how much it explores.
- It assumes sequential consistency: threads take turns, one step at a time, and
  each sees the latest writes.
- [Async workers](concurrency.md#async-workers) can pause at `Task.Yield()` and
  resume with their saved locals.
- It skips [redundant schedules](concurrency.md#reducing-the-number-of-schedules)
  that would give the same result.

Read [the concurrency limits](concurrency.md#what-the-proof-covers) before you
treat a passing check as evidence about a race.

## Other limits

### Purity checks and writes

[Purity checks](topics/side-effects.md#checking-purity) detect writes to memory
that already existed, including writes through a second reference to the same
object.

- Initializing a new object is allowed.
- Writing to a field of an object that was passed to a constructor is still a side
  effect.
- A proof can take one scalar by reference when all other inputs are scalars
  passed by value.
- If a by-reference value might be the same memory as another reference, span or
  field, the check can be skipped.

### Console output

A purity check reports `Console.Write`, `Console.WriteLine` and the F# calls below
as side effects. More complex I/O can cause a skip.

For F#, the CLI and the [VS Code extension](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove)
recognize `printf` and `printfn` when all of these hold:

- The call is a statement on its own.
- It prints literal text, or one `int` with `%A`, `%d` or `%i`.
- The `int` is a constant, an argument or a local.

When checking ordinary postconditions, the verifier assumes that the console write
completes normally and changes no program state. Custom formatters, other argument
types and computed arguments can still cause a skipped proof.

### Static constructors and static fields

A static constructor runs once, before a type is first used. DotNetProve models
the ones that store only:

- constants or null
- F# union cases without fields
- lambda caches that the compiler generates (`<>c` in C#, `@_instance` in F#)

It **skips** specs that reach other static constructors, apart from the two cases
below. It also skips a read of a mutable static field that an assembly outside the
proof could set. That includes public fields, protected fields in externally
visible types, and internal fields that a friend assembly outside the proof can
access.

#### A single static readonly object

DotNetProve can also prove a helper whose type initializes one static readonly
field with `new object()` or a small object, such as a record built from literals
and defaults. A helper that reads that field still needs a model for its value.

Both the helper's class and the class of the new object must:

- be non-generic
- have automatic layout
- derive directly from `object`
- have value-type fields only of primitive scalars, enums or nullable versions of
  those

The class of the new object must also have no static constructor, finalizer or
invariant, and its constructor may only copy arguments into its fields and call
the base constructor.

#### F# union startup code

For F# unions, the prover follows the compiler's initialization flag into the
file's startup code. It checks the invariant when a `static let` creates a case
from constants. A getter can use the stored value when only that initializer
writes it. See [UnionStartup.fs](../tests/fsharp/UnionStartup.fs).

- This covers straight-line startup code for one union with direct case factories.
- A proof that uses those values also needs the file initializer to pass on its
  own. An invariant that reads a static value set later in the file can prevent
  this.
- Other calls, and writes to unrelated types, still prevent the prover from using
  the initialized values.

### Library methods

`Math.Abs(int)` and `Math.Abs(long)` are modeled directly. Each call must show that
the argument isn't the type's minimum value, whose absolute value would overflow.

DotNetProve skips specs that reach any of these:

- members of `String` that it doesn't model
- unsupported collections and generic types
- dynamic or pointer-based `stackalloc`
- virtual calls on an open hierarchy, where the prover can't know every override

### Hardware intrinsics

.NET has faster versions of some methods that use AVX or NEON instructions when
the processor has them. The report marks the software path when the prover
takes `IsSupported` as false. This leaves the AVX or NEON implementation unchecked.
When a workflow depends on that assumption, `--workflow` returns `unresolved`
and discovery reports `Incomplete`. A processor that supports the instruction
could reach additional states.

The separate `Vector128` integer lane model checks `Create(int, int, int, int)`
and `GetElement<int>`, including the index bounds, independently of the processor.
