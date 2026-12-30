# F# functions, options and patterns

Use this page to find out whether DotNetProve can follow an F# feature in the
code you want to check, and what to write when it can't. Each section starts
with the common case and lists the limits after it.

| Your code uses | Section |
| --- | --- |
| Closures, partial application, `>>`, `result { ... }` | [Functions and computation expressions](#f-functions-and-computation-expressions) |
| A helper the prover can't read, such as a hash | [Opaque deterministic helpers](#opaque-deterministic-helpers) |
| Active patterns or `Choice` | [Active patterns and Choice](#f-active-patterns-and-choice) |
| `option`, `voption` or `Result` | [Options and results in fields](#options-and-results-in-fields) |
| Tuples, `struct (a, b)`, or `=` on records | [Struct tuples and record equality](#struct-tuples-and-record-equality) |
| `DateTimeOffset`, `DateTime` or `TimeSpan` | [Comparing time values](#comparing-time-values) |
| `Seq.forall` and `Seq.exists` | [Integer ranges and runes](#integer-ranges-and-runes) |
| Lists | [F# lists](fsharp-lists.md), a separate page |

When a feature is unsupported, the check can't give an answer: the claim stays
open, and it is neither proved nor refuted.

## Integer ranges and runes

```fsharp no-check reason="Excerpt from tests/validation-fsharp/Specs.fs"
[<Prove>]
let hasEnd (a: int) (b: int) =
    (seq { a .. b } |> Seq.exists (fun i -> i = b)) = (a <= b)
```

The upper endpoint is inclusive even when `b` is `Int32.MaxValue`.
When `a > b`, this range is empty. Then `Seq.exists` returns false and
`Seq.forall` returns true. Both predicates also accept `seq { a .. step .. b }`.
A negative step scans downwards and a zero step throws.

The callback must be read-only. The prover checks it only at positions the
scan reaches. For example, `stopsBeforeDivision` in the
[validation checks](../../tests/validation-fsharp/Specs.fs) finds a match at
−1, so it never divides by zero at the next position. For text, use a range
of UTF-16 indices or [scan runes](text-and-numbers.md#unicode-categories-and-runes)
when a character can span two positions.

### Enumerating an integer range or list

For a range such as `seq { a .. step .. b }`, a successful first
`MoveNext()` puts the enumerator on `a`. Each following move checks
the next mathematical value against the inclusive end before converting
it to `int`. For example, `Int32.MaxValue - 1 .. Int32.MaxValue` stops
after two values. A negative step includes the lower endpoint when the
range lands on it.

The [sequence tests](../../tests/fsharp/SequenceIterators.fs) also check
local enumerators over indexed F# lists of integers and plain numeric
structs. Two references to the same enumerator advance together. Calling
`GetEnumerator()` twice gives independent positions. Read `Current`
only after a successful move. Reading it before the first move or after
exhaustion throws `InvalidOperationException`.

The prover tracks disposal and skips subsequent reads and moves.
An arbitrary input enumerator can run custom code and remains unsupported.
A loop over an enumerator still needs a separate argument for termination
and for any property of the whole traversal.

## F# functions and computation expressions

A closure is a function value that remembers variables from the code around it.
The prover follows calls to known closures and sees the values they captured.
Captured values can include references to mutable objects. Changes to those
objects are visible to the caller.

A [custom computation expression](../how-to/check-computation-expressions.md)
can use ordinary F# builder methods without `inline`. The prover runs the
compiled builder. The builder decides whether to invoke the continuation (the
code after `let!`), how often and with which arguments.

### Captured mutable variables

When a closure captures a `let mutable`, F# can store the variable in a small
shared object, a local `FSharpRef` cell. The closure and its caller then share
the cell, so each sees the other's writes:

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Bindings.fs"
[<MethodImpl(MethodImplOptions.NoInlining)>]
let read (f: unit -> int) = f()

[<ProveFails("returns false")>]
let staleCapture replace =
    let mutable selected = { Posted = 1 }
    let get = fun () -> selected.Posted
    if replace then selected <- { Posted = 7 }
    read get = 1

[<Prove>]
let writeInClosure (replace: bool) =
    let mutable value = 1
    let update () =
        if replace then value <- 7
        value
    let result = read update
    result = value && value = (if replace then 7 else 1)
```

`staleCapture` fails when `replace = true`: `get` reads the variable when it is
called, so it returns 7. In `writeInClosure` the write happens inside the closure
and the caller sees it. Compare them with `captureAlias` in the
[same file](../../tests/immutability-fsharp/Bindings.fs).

- The prover models construction, `get_contents` and `set_contents` for integral
  values up to 64 bits, Booleans, supported enums and sealed F# reference
  records.
- The cell allocation counts for `NoAlloc`.
- A cell supplied as a spec input is unsupported.

### Closures and builders

Supported call shapes:

- Single-argument functions, `unit -> 'T` thunks (functions that delay some
  work until called) and optimized functions with two through five arguments.
- A branch that selects a closure locally or returns it from a helper. Each path
  keeps its own captured values, even when both closures use the same generated
  method. See the [higher-order examples](../../tests/functions-fsharp/HigherOrder.fs).
- [Function composition and partial application](../../tests/functions-fsharp/Pipelines.fs):
  `f >> g` and `g << f` with known callbacks. Applying an optimized binary
  function to its first argument captures that argument and delays the body
  until the second argument arrives. Creating the partial application can
  allocate.
- The [tested builders](../../tests/functions-fsharp/Specs.fs) use `let!`,
  `return`, `return!`, `Delay` and `Run`. A builder can also delegate `Bind` to
  `Result.bind` or `Option.bind`. Only `Ok` and `Some` call the continuation.

Limits and workarounds:

- The compiler must supply a concrete closure with a matching `Invoke` body. A
  spec cannot quantify over arbitrary functions, so a spec with a parameter such
  as `f: int -> int` is skipped.
- The normal limits on compiled methods still apply, including those on
  asynchronous workflows and exception handling.
- If a captured callback returns only `Ok`, F# can generalize its error
  type and emit an unsupported `FSharpTypeFunc`. Give the callback a
  concrete return type, for example `let next x : Result<bool,string> = Ok (x > 0)`.
- A module-level builder can be a fieldless class with an empty constructor
  if the file initializer is also supported. If startup code prevents a
  check, try a local builder instance when that preserves the behavior.
- A callback passed to a method that the prover replaces with a contract
  summary is unsupported. (For a call to a method with a contract, the prover can
  use the contract instead of the body.) The prover needs the method body to
  follow what happens to captured state.

### FsToolkit examples

DotNetProve follows the compiled builder and module functions. The
[FsToolkit.ErrorHandling tests](../../tests/fstoolkit-fsharp/Specs.fs) use package version
5.2.0. Build in Release and set `CopyLocalLockFileAssemblies` to `true` in
your proof project so the prover can read the package DLL beside your assembly.
Use `open FsToolkit.ErrorHandling` to bring the builders into scope.
The VS Code extension builds a separate Release copy for saved files and
unsaved edits. You can keep debugging your application in Debug. Code
inside `#if DEBUG` is absent from the proof unless the proof build also
defines `DEBUG`.

| Expression or function | What the examples check |
| --- | --- |
| `result`, `Result.requireTrue`, `Result.check` | A successful `do!` continues with `Ok ()`. An error stops the computation. |
| `option`, `resultOption`, `ResultOption.map`, `Option.traverseResult` | An absent value stays distinct from an error and from a present value. |
| `Result.zip`, `validation` with `and!` | Both items in a pair and the order of two validation errors. |
| `List.traverseResultM`, `List.sequenceResultM`, `List.traverseOptionM` | The output values and their order on a two-item list with arbitrary integers. |
| `taskResult`, `TaskResult.ofResult`, `TaskResult.map`, `TaskResult.bind` | A directly awaited task returns the transformed value or the first error. |
| `asyncResult`, `AsyncResult.ofResult`, `AsyncResult.map`, `AsyncResult.bind` | Each run executes the delayed computation. An error skips the success callback. |

For a form that collects errors with `and!`, check the success and error cases
separately. In the [eight-field example](../../tests/fstoolkit-fsharp/Validation.fs),
`allErrorsOkMeansPresent` checks every field on success. `collectsBothEnds`
checks that two missing fields produce at least two errors. The solver can
reuse the shared string constraints across these checks within a spec.
The error list remains available to inspect.

To check `taskResult`, await it directly inside a `[<Prove>]` function that
returns `Task<bool>`. You can also await a local F# helper that returns
`TaskResult.ofResult` directly. For example, `taskInput` checks both cases
of an arbitrary result, including the original error string.

```fsharp no-check reason="Excerpt from tests/fstoolkit-fsharp/Specs.fs"
[<Prove>]
let taskInput (input: Result<int,string>) = task {
    let! actual = taskResult {
        let! x = input
        return x + 1
    }
    return actual = Result.map ((+) 1) input
}
```

For `asyncResult`, compare the value of `Async.RunSynchronously work` in a
Boolean spec. The prover skips a spec that returns `Async<_>` because
constructing the workflow leaves its assertions unexecuted.
The [`asyncDeferred` test](../../tests/fstoolkit-fsharp/Specs.fs)
checks that creating a workflow leaves a captured counter unchanged and
running it twice increments the counter twice.

These checks cover sequential computations with already available results.
Suspension or external awaits in a nested result task, explicit timeouts or
cancellation in `RunSynchronously`, and task or workflow identity comparisons
are unsupported. The list examples leave arbitrary-length traversal open.
Debug can retain builder calls and generic closures that the prover skips,
including in `List.sequenceResultM`.

## Opaque deterministic helpers

Some helpers do work that the prover can't follow, such as computing a SHA-256
hash. Often your rule doesn't care what the hash is. It needs only that hashing
the same title twice gives the same text.

You can tell the prover to rely on that alone. The helper is then **opaque**: the
prover doesn't look inside it at the call. It is assumed to be **deterministic**:
equal inputs give equal outputs. This example from the
[radio project](../../tests/radio/Radio.fs) marks a helper and uses it in two
specs:

```fsharp no-check reason="Excerpt from tests/radio/Radio.fs"
[<OpaqueDeterministic>]
[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let titleFingerprint (title: string) =
    System.Text.Encoding.UTF8.GetBytes(if isNull title then "" else title)
    |> System.Security.Cryptography.SHA256.HashData
    |> Convert.ToHexString

[<Prove>]
let sameTitle a b = a <> b || titleFingerprint a = titleFingerprint b

[<Prove; ProveFails>]
let uniqueFingerprints a b = a = b || titleFingerprint a <> titleFingerprint b
```

- `sameTitle` says that equal titles have equal fingerprints. That is exactly
  the assumption, so it is proved.
- `uniqueFingerprints` says that different titles have different fingerprints.
  Nothing in the assumption promises that, so it fails. This negative test checks
  the limits of the model. It gives no evidence about the real hash function.

The result names the assumption it depends on:

```text
ok   sameTitle (nint 64): proved (conditional on pure, total, deterministic Radio::titleFingerprint(String)String)
```

"Total" means that the helper returns normally for every input. In a JSON report
the status is `conditional`: the proof is only as good as the assumption about
the helper.

### Numbers, enums and several arguments

A helper can take one or more arguments. Each argument and the result must be a
string, `bool`, `char`, integer or enum. This C# example uses a weight and a
service name:

```csharp
static class Shipping
{
    [OpaqueDeterministic]
    static int Fee(int grams, string service) => HashCode.Combine(grams, service);

    [Prove]
    static bool SameFee(int grams, string service) => Fee(grams, service) == Fee(grams, service);

    [Prove]
    static bool IgnoresWeight(int first, int second) => Fee(first, "air") == Fee(second, "air");
}
```

```text
ok   SameFee (nint 64): proved (conditional on pure, total, deterministic Shipping::Fee(Int32,String)Int32)
```

`SameFee` holds because both calls have equal arguments. `IgnoresWeight` fails,
since different weights may give different fees. Nothing else is known about a
result, so a claim such as `Fee(grams, service) >= 0` fails too. To state facts
about the result, write a [trusted contract](../topics/trusted-contracts.md).

Strings compare by their text. Other values compare after conversion to the
parameter's type.

### What the prover assumes

| Assumed about the helper | Not assumed |
| --- | --- |
| It is pure: it changes nothing. | Equal results are the same string object. |
| It returns normally on every input it receives, including null when allowed. | The output has a certain format or range. |
| Equal arguments give equal results. | A string result is non-null. |
| | Different inputs give different results. |

Counterexamples also depend on the assumption, so one may use an output that the
real helper never returns. Reports include helpers used indirectly through a
callee's contract.

To have the prover check that a helper is deterministic, use `[<Deterministic>]`
(`[Deterministic]` in C#). It requests a separate check of supported code.

### Which helpers qualify

- The helper must be a static, non-generic function without contracts. Its
  arguments and result must be
  [strings, `bool`, `char`, integers or enums](#numbers-enums-and-several-arguments).
- The spec must be a `Prove`, `ProveFails` or `StateMachine` spec that needs only
  repeatability. [`Reachable`](#reachable-states) checks have extra rules.
- A method with `Pure`, `Deterministic`, `Requires` or `Ensures` can call a helper
  that carries the marker itself. Its proof and the proofs of callers that
  rely on its contract are conditional on that helper. With
  [`--check-callers`](../cli.md), this includes unannotated callers checking
  a precondition when the callee's promise uses an opaque helper. The
  caller still has to establish the precondition.
- A caller checking only `NoThrow` can rely on an
  [approved opaque model](../topics/assumptions.md#approve-external-contracts).
  A `NoAlloc` check also needs explicit approval of `NoAlloc`.
- The prover rejects `[MustThrow]` on an opaque helper because the model assumes
  normal return.

### Choose where to declare it

| Declare it on | How | Applies to |
| --- | --- | --- |
| The helper | F#: `[<OpaqueDeterministic; MethodImpl(MethodImplOptions.NoInlining)>]`, after opening `System.Runtime.CompilerServices`. C#: `[OpaqueDeterministic]`. | Calls to that helper. |
| One spec | F#: `[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]`. C#: `[Prove, OpaqueDeterministic("Rotation::fingerprint")]`. It works the same way next to `StateMachine` or `Reachable`. | That spec. The implementation stays as it is. |
| The whole run | CLI option `--opaque Rotation::fingerprint` or MCP argument `"opaque": ["Rotation::fingerprint"]`. | Every `Prove`, `ProveFails`, `StateMachine` and `Reachable` spec in the run. |

The [F# purity convention](../topics/side-effects.md#f-purity-by-convention)
leaves the body of a helper marked `[<OpaqueDeterministic>]` unchecked.
An explicit `[<Pure>]` still requests a check of that body.

When you name a helper, use the exact compiled type and method name. If several
overloads qualify, give the full signature that the error lists, such as
`Shipping::Fee(Int32,String)Int32`. A `string -> string` overload is chosen
without one.

A run-wide override changes only those specs. In other checked methods, such as
a `[NoThrow]` method or one with contracts, the prover reads the helper's real
code, including in the helper's own checks. If it
can't follow that code, the method is skipped, as it is without the override.
Adding `[ProveFails]` to such a method doesn't change this.

The attribute must exist in your project. Run `dotnet prove annotations fsharp`
or `dotnet prove annotations csharp` for the matching declarations. Temporary
specs receive them automatically, and the target project stays unchanged. The
prover intentionally matches `OpaqueDeterministicAttribute` by short type name,
so an internal attribute in `namespace global` with a parameterless constructor
works.

### Keep the call in Release builds

Release optimization can copy a small helper's body into its caller, which is
called inlining. That erases the call and its marker. This is why the F# example
adds `NoInlining`. Named overrides normally require a surviving call too.

There is one exception, for the exact
[F# fingerprint example](../../tests/radio/Rotation.fs). The prover also
recognizes an inlined sequence of these three calls when that sequence is the
entire helper body:

1. `Encoding.UTF8.GetBytes(string)`
2. `SHA256.HashData(byte[])`
3. `Convert.ToHexString(byte[])`

This covers **all identical sequences** in the same module that load the input
from an argument or local. The compiled code cannot identify which copies
originated in that helper. Use this only if the assumption holds at every such
site.

For instance, `GetBytes` throws on null, which would break the assumption that
the helper returns normally. The rotation example maps a missing title to empty
text before calling `fingerprint`. The separate
[`nonNullTitle` check](../../tests/radio/RotationChecks.fs) verifies that input
without the opaque assumption.

### Paths that never call the helper

When the solver establishes that `Prove.Assume` makes the call unreachable, it
can check that path without any assumption about the helper. In the rotation
example, `unlistedLate` assumes that the song isn't in the catalog. Its title is
never hashed, so the result is plain `proved`.

### Workflows with opaque helpers

You can skip this section unless you check a
[state machine](../topics/state-machines.md) that calls an opaque helper.

Different workflow steps must agree on the output for a given input. If the
helper returns `"x"` for a title in step one, it returns `"x"` for that title in
step three.

When finite graph exploration (trying every state and command of a small
workflow) finds a possible failure involving an opaque helper, the prover
rechecks it from the initial state with one interpretation of the helper across
the history. An interpretation is one fixed choice of outputs. If induction
remains inconclusive and no consistent failure appears within six commands, the
result is `skipped`. See the
[workflow regressions](../../tests/workflow-soundness/csharp/Rules.cs).

#### Reachable states

A `Reachable` check asks for a **witness**, a list of commands that leads to a
certain state. [Finding a reachable state](../business-rules.md#finding-a-reachable-state)
introduces it.

- A conditional witness requires the goal to hold for the same commands across
  all allowed deterministic interpretations.
- The prover fixes the command cases, direct inputs and reuse of F# `Choice`
  instances, leaving unprinted data free. A displayed state is an example.
- If a candidate requires a particular output, the prover tries up to three other
  inputs at the same depth, then longer histories, up to six commands. Each extra
  command can more than double the work, so it stops earlier when the next step
  would probably pass a fixed amount of solver work. The limit does not depend on
  the speed of the machine. It is about five seconds on a fast one.
  It checks safety independently, always through the full search.
- Without a confirmed witness or a concrete failure, the result stays unresolved.

### Discovery, inference and mutation

- Discovery withholds a stronger precondition when checking a caller requires
  this assumption.
- Inference suppresses verified suggestions that depend on opaque helpers.
- Mutation and contract mutation run their trials under the same assumption as
  the proofs they stand for. Each affected row lists the helpers in
  `opaqueAssumptions`, and the text report adds a `conditional on` line. A kill
  means the proof run would report the failure. It may use a result that the
  real helper never returns.

## F# active patterns and Choice

Match a complete active pattern (one that covers every input) in a Boolean spec
and check each case against the original input:

```fsharp
let (|Even|Odd|) (n: int) =
    if n % 2 = 0 then Even else Odd

[<Prove>]
let parity (n: int) =
    match n with
    | Even -> n &&& 1 = 0
    | Odd -> n &&& 1 = 1
```

The spec tests the low bit instead of repeating `%`. The remainder of a negative
odd integer can be `-1`, so checking the low bit gives an independent parity
test. Changing the test in the pattern to `n % 2 = 1` sends zero to `Odd` and
breaks the spec.

### Null and NonNull

For a `string | null` input, match `Null` or use a guarded `NonNull` case.
The [name validator](../../tests/fstoolkit-fsharp/Validation.fs) accepts
`NonNull text when text.Length > 0`. Both null and the empty string must
produce an error. The compiler represents the pattern as
`Choice<unit, string>`. The prover follows both cases even when a library
such as FsToolkit references an older version of FSharp.Core.

### Partial and parameterised patterns

A partial pattern may not match. It can return a Boolean or an option, including
when parameterised, for example by a catalog. The
[radio example](../../tests/radio/Radio.fs) has one of each:

```fsharp no-check reason="Excerpt from tests/radio/Radio.fs"
let (|MissedSlot|_|) last song = missedSlot last song
let (|OnFile|_|) (catalog: Catalog) song = Map.tryFind song.Code catalog.Titles

let classify (catalog: Catalog) song =
    match song with
    | MissedSlot catalog.LastAired -> TooLate
    | OnFile catalog prior -> if prior = song.Title then Repeat else TitleMismatch
    | _ -> FreshPick
```

The prover follows the generated calls and branches. Each operation inside the
pattern must be supported. Single-case and partial patterns use the ordinary
rules for their compiled results, including `option`, `voption` and `bool`.

### Choice values

Complete patterns with two through seven cases return F# `Choice` values. You
can also take a `Choice` as an argument or build one locally.

- Arguments and local choices can carry another choice, an F#
  record, `unit`, integers up to 64 bits, enums, characters, booleans or strings.
- Only the selected case contributes to structural equality, which
  compares contents.
- A null choice differs from a case holding null.

A counterexample shows the path to the value. For example,
`v.Choice1Of2.Choice2Of2 = 42` identifies both matches and the value that
breaks the spec: `v` is a `Choice1Of2` that holds a `Choice2Of2` that holds 42.

### Equal contents or the same object

Use `=` to compare contents and `obj.ReferenceEquals` or
`LanguagePrimitives.PhysicalEquality` to check sharing, which means that two
names refer to one object.

- Two inputs may refer to the same choice.
- Each construction allocates a distinct wrapper and counts toward `NoAlloc`.
- Two wrappers can still share a mutable record, so a write through one can
  affect a read through the other.

When replaying an identity check, reuse the same instance for matching labels:

| Shown in the counterexample | What to create |
| --- | --- |
| `"test" (4 chars) #1` and `"test" (4 chars) #2` | Two separate string instances, even though their text matches. |
| `Choice1Of2(32)#1` twice in a command history | One inner choice, shared by both. The enclosing commands can still be distinct. |

### Records and nulls inside a Choice

- Structural comparison supports ordinary reference and struct records with
  integral or string fields.
- Records marked `[<ReferenceEquality>]` compare by identity. When a record comes
  from an array, the model retains its fields but lacks its identity, so
  reference equality remains unresolved.
- On a normal contracted return, the selected payload must satisfy its
  nullability annotation at each nesting level. A nullable outer choice can be
  null, but a present case still owes its payload guarantee.
- Custom equality, ambiguous payload types and choices stored in record fields
  remain unresolved.
- The pattern body must itself be supported.

See the [active pattern tests](../../tests/fsharp/ActivePatterns.fs) and the
[state machine examples](../topics/state-machines.md#guards-and-data-carrying-states).

## Options and results in fields

`option`, `voption` and `Result` work as arguments, local values and fields.
Pattern match on them as usual:

```fsharp
[<Prove>]
let makeRes (b:bool) (n:int) =
    let r = if b then Ok n else Error n
    match r with Ok v -> b && v=n | Error e -> not b && e=n
```

Supported:

- Integral payloads, strings and `unit`. Constructors, pattern matching and structural
  equality retain the case and payload.
- A [result contract](../../tests/validation-fsharp/Inputs.fs) can inspect
  a tuple such as `Ok (name, count)`, a fieldless union or an option of
  that union. Callers can use the promised properties. For example, a
  promise that the name is nonempty leaves the count unspecified.
  [Tuple items](../../tests/validation-fsharp/Composition.fs) can also be
  options or reference records. For `Result<Key * string option, string>`,
  match `Ok (key, Some text)` to promise `key.Code = text`. That promise
  still allows `Ok (key, None)`.
- Fieldless unions with generated equality in either arm of a `Result`.
  For example, [`okEquality`](../../tests/determinism-fsharp/Specs.fs) compares
  `take n = Ok Accepted`. Another success case and every error compare unequal.
- These cases in fields of reference records and classes. A struct can have
  `option` and `voption` fields, but not a `Result`: `default` would make it
  an `Ok` that holds null.
- A `Result<int option, string>` argument can be `Ok None`, `Ok (Some n)`
  or `Error e`. Local results can also carry lists and pairs, as in the
  [FsToolkit examples](#fstoolkit-examples).
- Arguments and fields that carry a sealed reference type, including the
  containing F# record. Both arms of a `Result` can carry records.
  In an `Ensures`, pass `Contract.Result<Result<Order,string>>()` to a
  helper that pattern matches on the result. In the
  [parser tests](../../tests/map-contracts-fsharp/Specs.fs), `parse` promises a
  code different from `""` on success. Its caller `parsedCode` can use that
  guarantee. The contract leaves the order's name unspecified.
- Either arm of a `Result` can hold a list, an `option` or a `voption`.
  For example, `Result<int option, FieldError list>` can distinguish a
  missing field (`Ok None`), a valid zero (`Ok (Some 0)`) and invalid input
  (`Error [error]`). In the [F# tests](../../tests/fsharp/Functional.fs),
  `okOption` checks a parser and `inspectErrors` checks the field and error
  code in a singleton list. The usual [list limits](fsharp-lists.md) apply.
- An integral list in a `Result` parameter supports structural equality,
  reversal and quantified predicates. For a list of non-null records,
  `accountScan` checks a field predicate with `List.forall` and `List.exists`.
  These predicates also work on record lists in either arm of a `Result`
  field when the prover can track the list through the field's writes.
  In `replacedBatch`, two arguments can refer to the same batch. Writing
  through one can replace the list read through the other.
- A contract can describe a returned `Result<string option, int>` or
  `Result<int, string list>`. The tests `wrapString` and `stringFailure`
  use helper predicates to specify the returned text as well as the tag.
  With nullable checking enabled, the prover checks the selected arm on
  return. A caller can read a `string list` element without a null check.
  An element of a `(string | null) list` can still be null.
  For `string option` and `string voption`, only `Some` and `ValueSome`
  carry a string that must be non-null. `None` and `ValueNone` remain valid.

Watch for:

- Reading the value of `None` or `ValueNone` fails a proof.
- The prover skips comparisons that depend on a struct's custom equality,
  even when the struct is inside a pair, option or list in a `Result`.
- For record payloads, pattern match and compare the relevant fields explicitly.
  For example, match `Ok (Some employee)` and check `employee.Id` directly.
  Structural equality of record payloads remains unsupported. This includes
  structs with custom equality inside options and lists. A skipped comparison
  leaves the claim open.
- A tag or length check can work even when the prover cannot read a nested
  list element. For example, `Result<string list list, string | null>`
  admits `Error null` regardless of the element annotations in `Ok`.
- With nullable checking, `Some null` in an `(Employee | null) option` is
  distinct from `None`.

### The same option object

`=` compares what two options hold. `obj.ReferenceEquals` asks whether they are
one object:

- Copying an `option` field keeps the same object.
- Each `Some song` you write creates a new object, even for the same song.
- Two `None` values always match, because `None` is null.

This rule from the [radio workflow](../../tests/radio/Radio.fs) checks that
`Play` moves the queued song to the current slot instead of making a new option:

```fsharp no-check reason="Excerpt from tests/radio/Radio.fs"
let staysOnDeck before command after =
    match command with
    | Play -> obj.ReferenceEquals(before.Next, after.Current)
    | Queue _ -> obj.ReferenceEquals(before.Current, after.Current)
```

To ask whether two options hold the same song object, pattern match first and
compare the songs.

### Payloads with an invariant

An object invariant is a condition that an object must always meet, such as a
meter whose count is never negative. When a parameter wraps an object with an
invariant, the active case supplies that invariant on entry. A writer must
preserve it on return. For example, a method taking `Result<Meter, string>` must
leave the original meter valid on the `Ok` path, even if the method returns an
error.

### Records that point to each other

[Check a manager assignment](../how-to/check-managers.md) shows how to
compare employee IDs. A direct reference can point back to the employee.
Following a chain can exhaust the prover's
[object pool](objects.md#following-object-references), the limited number of
objects it tracks for each type. A report that more objects are needed leaves
the claim open.

## Struct tuples and record equality

A struct tuple returns several values without an allocation. DotNetProve follows
its items like the fields of a small struct:

```fsharp
let sort2 (a: int64) (b: int64) = if a <= b then struct (a, b) else struct (b, a)

[<Prove>]
let sorted (a: int64) (b: int64) =
    let struct (x, y) = sort2 a b
    x <= y
```

- A struct tuple can have two to seven items. Each item is a number, a Boolean, a
  `char`, an enum or a struct made only of those.
- A tuple holding a string, record, option or other reference is skipped. The report
  says `a struct tuple holding` and names the type.

For an F# reference record such as
`type Playlist<'note> = { Note: 'note; Last: int64 option }`, use a
concrete type in a spec. Field reads and record updates use the layout of
that instantiation. For example, with `p: Playlist<int>`, you can check
`{ p with Last = Some 1L }.Note = p.Note`. This support covers the record
constructor and field getters. Other generic members can still be skipped.

You can also compare two records with `=` or `<>`. The prover runs the equality code
that the F# compiler generated, including for records inside records. For custom
equality, compare the fields that matter in the spec.

Use `fst (Contract.Result<int * int>())` in an `Ensures` to constrain the
first item of a returned pair. A caller can use that guarantee. To rely on
the second item too, specify it with `snd`. You can also destructure the
result and check text items individually. See the [tuple and list
checks](../../tests/values-fsharp/Specs.fs).

For a list of records with `int` and `string` fields, `List.map` can project a
field or construct a new immutable record from those fields. The prover
can also track the length when the new record has an option or a fieldless
union, or the list is returned inside another record. It checks the mapper
even if the spec only reads the length. A write or a
safety check it cannot discharge can prevent the proof.

An ordinary F# tuple can have two to seven items too. `<`, `<=`, `>`, `>=` and `=`
compare tuples item by item when every item is an integer, a Boolean, a `char`,
an enum, a `float32` or a `float`. Text items remain unsupported.

A tie on `0.0` and `-0.0` passes the decision to the next item. For example,
`(-0.0, 1) < (0.0, 2)` holds. If a comparison reaches a NaN, all five
operators return false, even for `(nan, 1) = (nan, 1)`. An earlier
difference still decides `(0, nan) < (1, nan)`. F# `compare` uses a
different ordering. See [CollectorLoops.fs](../../tests/fsharp/CollectorLoops.fs)
for examples with `List.maxBy` and `List.minBy`.

When two tuple keys contain ratios of integers converted to `float`, the
prover can compare them by multiplying across. It first proves on the
current path that both numerators fit in `int32` and both denominators
are positive powers of two up to 2³¹. The divisions are then exact and
the products fit in `int64`. Otherwise it keeps floating-point semantics.

Rounding can turn a strict ordering into a tie. At `n = 1073741824`,
`(n - 1) / n` and `(n - 2) / (n - 1)` give the same double-precision
value even though the first cross product exceeds the second by one.
See [ScanAndRatio.fs](../../tests/fsharp/ScanAndRatio.fs) for the example.

See [StructValues.fs](../../tests/fsharp/StructValues.fs) and
[StructContents.fs](../../tests/fsharp/StructContents.fs) for larger examples and
for claims that must fail.

## Comparing time values

`DateTimeOffset`, `DateTime` and `TimeSpan` can be scalar inputs (plain
arguments), record fields, option payloads and workflow data. Compare the values
directly. This spec from the [radio checks](../../tests/radio/Radio.fs) is proved:

```fsharp no-check reason="Excerpt from tests/radio/Radio.fs"
[<Prove>]
let calendar (t: DateTime) (u: DateTime) (a: TimeSpan) (b: TimeSpan) =
    (t <= u && u <= t) = (t = u) && (a < b || a = b || a > b)
```

The prover treats each value as a number of ticks:

| Type | Compared by | Read it with |
| --- | --- | --- |
| `DateTimeOffset` | UTC ticks | `UtcTicks` |
| `DateTime` | Clock ticks | `Ticks` |
| `TimeSpan` | Signed ticks | `Ticks` |

Dates range from zero through 3155378975999999999 ticks. All signed 64-bit
durations are allowed. Dates read from array fields, lists, maps and
dictionaries have the same range as ordinary date arguments.

### Calculating with time values

You can also add, subtract and convert time values. This works the same way in C#
and F#. The first of these specs from [Framework.fs](../../tests/fsharp/Framework.fs)
says that a login that is more than 15 minutes old was issued before now. The second
forgets that .NET has a last date:

```fsharp no-check reason="Excerpt from tests/fsharp/Framework.fs"
[<Prove>]
let expiry (now: DateTime) (issued: DateTime) = not (now - issued > TimeSpan.FromMinutes 15.0) || now > issued

[<ProveFails("makes a date out of range")>]
let nextDay (day: DateTime) = day.AddDays 1.0 > day
```

`nextDay` fails with a day at the end of the year 9999, where `AddDays` throws. Limit
the date with `Prove.Assume` or a `Requires` to rule that out.

To compare calendar days, you can divide each tick count by the same positive
constant. The `byDay` spec checks that this gives the same order as `Date`.

```fsharp no-check reason="Excerpt from tests/fsharp/Framework.fs"
[<Prove>]
let byDay (a: DateTime) (b: DateTime) =
    (a.Ticks / TimeSpan.TicksPerDay < b.Ticks / TimeSpan.TicksPerDay) = (a.Date < b.Date)
```

Two times on the same day have equal quotients. For example, ticks 2 and 3
both fall on the first day, so a later time need not mean a later day.

| Type | Supported |
| --- | --- |
| `TimeSpan` | `+`, `-`, negation, `Duration`, `FromDays` to `FromMilliseconds` with one number, `FromTicks`, `Days` to `Milliseconds`, `TotalDays` to `TotalMilliseconds`, and `new TimeSpan` from ticks or from hours, minutes and seconds |
| `DateTime` | `+` and `-`, `AddDays` to `AddMilliseconds`, `AddTicks`, `Date`, `TimeOfDay`, `DayOfWeek`, `Hour` to `Millisecond`, and `Year`, `Month`, `Day` and `new DateTime` from ticks or year, month and day |
| `DateOnly` | Construction from year, month and day, comparisons, `DayNumber`, `Year`, `Month` and `Day` |
| `DateTimeOffset` | The difference between two values, addition and subtraction of a `TimeSpan`, `AddTicks`, `AddDays` through `AddMilliseconds`, `UtcDateTime`, `Ticks`, `Offset` and `Year` |

Calculations that .NET rejects fail a proof, in the same way as an index out of
range:

| The report says | What went wrong |
| --- | --- |
| `makes a date out of range` | The date would be before the year 1 or after 9999. |
| `overflows a TimeSpan` | The duration doesn't fit in 64 bits. |
| `makes a TimeSpan from NaN` | A `FromMinutes` or similar call got `NaN`. |
| `negates TimeSpan.MinValue` | `-t`, `Negate` or `Duration` has no result for the smallest duration. |

`AddDays` and similar calls take a `double`. .NET 7 changed how they round, and the
prover follows .NET 7 and later. For older targets it skips them. `AddTicks` and
adding a `TimeSpan` work for every target.

### Local dates and module values

`DateTimeOffset.Year` and `Ticks` use local time. For example, midnight on
January 1, 2000 at +01:00 is still in 1999 in UTC. Arithmetic keeps the
offset and checks that both clocks stay in range. When a value comes from
packed storage that retains only UTC ticks, the prover allows any valid
offset. This can produce a false failure.

For a `DateTimeOffset` parameter, the counterexample reports UTC ticks and
the signed offset in minutes. To replay it, construct the UTC value with
offset zero, then call `ToOffset` with the reported offset.

[Times.fs](../../tests/validation-fsharp/Times.fs) keeps a five-minute
`TimeSpan` and a `DateTimeOffset` in module-level bindings. Use literal
ticks or hours, minutes and seconds for the duration. A constant offset
date takes ticks or six calendar components followed by a constant duration.
The file initializer must be safe. A [module with a literal](../../tests/startup-fsharp/Rules.fs)
can also initialize a constant `DateTime`, a literal character set, or a fresh
array of strings or 32-bit integers filled by individual literal stores.
Unrelated checks and read-only predicates can run in the same module.
Reading these collections still needs its own model. An invalid date or
an outside write can block the initializer.

### Checking rules after parsing

[The parsing checks](../../tests/validation-fsharp/Specs.fs) use
`DateTimeOffset.TryParseExact` with `CultureInfo.InvariantCulture`. Use
`yyyy-MM-dd'T'HH:mm:sszzz` with `DateTimeStyles.None` or `AssumeUniversal`.
The [format examples](../../tests/validation-fsharp/Inputs.fs) also show
optional fractional seconds (`.FFFFFFF` before the offset) and a local
array of literal formats. With `AssumeUniversal`, a format can end in
`'Z'` instead of `zzz`. A null input string fails. The prover evaluates
literal text, including an exact [regex replacement](text-and-numbers.md#uri-escaping-regex-replacement-and-json-names),
with the selected formats and styles. For symbolic input it considers both
failure with a default result and success with any valid offset date. With the same formats and styles, parsing equal strings always
gives the same result, so a function that parses its argument can be
`Deterministic`. This lets you prove a bound
that your validator checks after parsing. For arbitrary strings, the model does not determine
which inputs parse or what instant they denote. Replay counterexamples that depend on
the input text.

### What the time model leaves out

- The model omits `DateTime.Kind` and skips time zone conversions.
- Only [determinism checks](../topics/side-effects.md#clock-readings-and-generated-values)
  model clock reads such as `DateTime.UtcNow`. For other checks, pass the
  current time as an argument to cover every possible time.
- `DateTime.AddMonths`, `AddYears`, other parsing
  calls and date formatting are skipped.
- The prover rejects raw reinterpretation such as `Unsafe.As<DateTime, long>`.
  The logical tick value describes comparisons and cannot represent the physical
  layout.

### Allocation checks

- Allocation checks count 16 bytes for each inline `DateTimeOffset` in a list or
  supported struct array.
- For a list created with an explicit capacity, the prover counts at least that
  much backing storage while the list remains live, including during `ToArray()`.
