# Replay a counterexample

The prover says that an input breaks your code. Does it really? The prover works
from a model of .NET and doesn't run anything. Replay runs your compiled spec on
the failing input and tells you what actually happened.

This page shows a [first replay](#try-it-on-a-division), explains [the
result](#reading-the-replay-line), lists [which inputs replay supports](#what-is-supported),
and covers [F# lists](#f-list-counterexamples), which need more care.

**Use `--replay` only with trusted assemblies and dependencies.** By default the
prover only reads the compiled code. With `--replay` it runs that code with your
permissions, and the code can have side effects such as writing files. Each
counterexample runs in a fresh .NET process with a five-second timeout.

## Try it on a division

Does dividing `1.0` by zero always give **positive** infinity? Ask DotNetProve to check every `double`.

```csharp
[Prove]
static bool SignedZero(double d) => d != 0 || 1 / d > 0;
```

<div class="fs-alt"></div>

```fsharp
[<Prove>]
let signedZero (d: float) = d <> 0.0 || 1.0 / d > 0.0
```

Read the rule as "if `d` is zero, then `1 / d` is greater than zero."

Run the [original check](../../tests/replay/Specs.cs) from the repository root with
[Z3 on your PATH](../cli.md#run-from-source).

```sh
dotnet build tests/replay -c Release -o out/replay
dotnet run -c Release --project src/DotNetProve -- out/replay/Specs.dll --only SignedZero --replay
```

```text
FAIL SignedZero (nint 64): returns false at Specs::SignedZero when d = -0
       replay #1 confirmed (returned false)
```

The first line is the prover's answer, and the second is the replay. Floating
point has a **negative zero**. It compares equal to zero, but `1 / -0.0` gives
negative infinity, which is not greater than zero. The command exits with code 1
because the check failed.

What does hold is that either sign of zero gives an infinity. To see that pass,
make this one-line change:

```diff
- static bool SignedZero(double d) => d != 0 || 1 / d > 0;
+ static bool SignedZero(double d) => d != 0 || double.IsInfinity(1 / d);
```

<div class="fs-alt"></div>

```diff
- let signedZero (d: float) = d <> 0.0 || 1.0 / d > 0.0
+ let signedZero (d: float) = d <> 0.0 || System.Double.IsInfinity(1.0 / d)
```

Run both commands again:

```text
ok   SignedZero (nint 64): proved
```

Undo the edit afterward to keep the test intact.

## Reading the replay line

The number in `replay #1` matches the position of the problem in the list for
that method.

| Replay says | Meaning |
| --- | --- |
| `confirmed` | .NET returned `false`, threw the predicted exception type, failed the selected postcondition or stored null at the selected field assignment. |
| `mismatch` | .NET did something else. The line shows what was expected and what happened instead. |
| `inconclusive` | The process timed out or failed. |
| `skipped` | Replay can't run this input. The reason is in parentheses. |

Replay is extra evidence. The proof verdict, exit code and MSBuild errors stay
the same whatever it finds.

For exceptions, replay checks the type. It doesn't check that the exception
came from the exact place the prover predicted.

For simple Code Contracts, the worker rewrites a copy of the assembly in
memory. It checks `Contract.Requires(bool)` on entry and evaluates supported
`Contract.Ensures(bool)` expressions after the method returns,
using the actual return value for `Contract.Result<T>()`. Only a failure at
the reported clause confirms that postcondition. A failed precondition or
a different failed clause produces a mismatch. The worker can also check
whether an instance field assignment actually stored null, even when the
method itself would return `true`. The DLL on disk stays unchanged.

For `Contract.OldValue`, the worker evaluates the operand after the
preconditions pass and before the body runs. Each call keeps its own
values, including recursive calls. For example, if the method changes
`data[0]` from 1 to 0, `Contract.OldValue(data[0])` still yields 1.
`Contract.OldValue(data)` saves the array reference, so reading element
zero through that reference yields 0. See the
[snapshot tests](../../tests/replay/Specs.cs).

The placement of a condition matters. In `OldValue(a[0] > 0 ? a[1] : 0)`,
both the choice and the selected read use the entry state. In
`a[0] > 0 ? OldValue(a[1]) : 0`, the choice uses the final state.

For indexed `Contract.ForAll` and `Contract.Exists` postconditions, replay
runs each predicate with the actual indices and return value. A predicate
can use `Contract.Result<T>()` on its own or in a separate clause from
`OldValue`. When a predicate needs an entry snapshot, replay saves the
input arrays before the body runs. Reads inside `OldValue` use the
saved elements, including reads used to calculate an index. Other reads
see the current elements. Short-circuit guards still control which reads
execute. See [array postconditions](arrays.md#index-expressions-and-bounds).

For example, replay confirms `OverflowException` for `Math.Abs(int.MinValue)`
and `Math.Abs(long.MinValue)`. See [why the position of a cast matters](../self-verification.md#when-is-widening-too-late).

Replay also checks for `ArgumentNullException` when the input string to
`Uri.EscapeDataString`, `Uri.UnescapeDataString` or `Regex.Replace` is null.
For an invalid literal pattern in `Regex.Replace`, it checks for
`RegexParseException`. See the [text replay tests](../../tests/replay/Specs.cs).

## What is supported

Replay runs static methods marked `[Prove]` or `[ProveFails]`, at the host's
native integer width.

Supported inputs:

- integers, enums, bools and chars
- `Half`, `float`, `double` and `decimal`
- nulls
- strings up to 16 UTF-16 code units (a C# `char` is one code unit)
- one-dimensional arrays of single values, such as numbers, up to 16 bytes in total
- F# lists, and records and unions like [those shown below](#f-list-counterexamples)
- F# records of strings when the prover has the complete text of each field,
  including longer timestamp samples
- `TextWriter.Null` and writers identified by a public parameterless constructor
  in the spec assembly, such as `new CountingWriter()` in the
  [writer checks](../../tests/replay/Specs.cs). With `--replay`, the worker
  runs the selected constructor before calling the spec. When two parameters
  share the writer, the worker passes the same instance to both. For
  `another TextWriter`, replay tries a fresh `StringWriter`. If the type
  tests exclude it, replay tries a `StreamWriter` over `Stream.Null`.
  If both types are excluded, replay skips the example. A confirmation
  applies to the concrete writer named in the result.

One large array case has a separate check. When a method checks only the
length or nullness of a byte array before calling `Encoding.Unicode.GetString`
on the whole array, the byte count determines the decoded length. To check
an oversized string, the worker keeps the reported bytes and fills the
remaining bytes with zeros. This can allocate about 2 GiB. The worker checks
for a 64-bit process, at least 8 GiB available to the GC and sufficient
memory headroom before trying the decode. Only an actual `OverflowException`
confirms the failure.

Replay skips:

- **Other incomplete strings and arrays.** The prover's answer contains only
  the beginning of them.
- **Unsupported signatures.**
- **Unsupported contracts**, including a quantified `OldValue` that needs
  a helper call or a predicate local, and contracts that require rewriting
  another assembly.
- **States introduced by loop induction.** To cover any number of iterations,
  the prover checks one iteration from every state the loop's invariant allows.
  The real loop may never reach the state that failed, and the input alone can't
  recreate it.

## F# list counterexamples

The replay reports in this section come from F# lists. The C# tabs show the
same checks using arrays and LINQ with the `Person` model from
[list pipelines](list-pipelines.md#filtering-records-by-a-total). Replay
support depends on the input types.

Follow [the income cutoff guide](../how-to/check-income.md) to produce a
failing list, replay it, and check the corrected implementation.

This section explains what the report shows for lists. After finding a failure,
the prover asks for a short input that triggers the same failure. It can show
records, nested lists and both cases of a
[decimal income union](list-pipelines.md#filtering-records-by-a-total). For
example, this spec from [IncomeLists.fs](../../tests/fsharp/IncomeLists.fs)
raises the cutoff to 10,001 where the policy says 10,000:

```csharp
[ProveFails("returns false")]
static bool IncludesTooMuch(Person[] people)
{
    Prove.Assume(people.All(Valid));
    var selected = people.Where(p => Total(p) <= 10_001m);
    return selected.SequenceEqual(people.Where(p => Total(p) <= 10_000m));
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/fsharp/IncomeLists.fs"
[<ProveFails("returns false")>]
let includesTooMuch (people: Person list) =
    Prove.Assume(List.forall valid people)
    let selected = List.filter (fun p -> total p <= 10_001m) people
    Prove.IsFilterOf(people, selected, fun p -> total p <= 10_000m)
```

Raising the cutoff this way can produce this report.

```text
people = [{ Name = ""; Incomes = [Freelancer 10001m] }]
people[0] Incomes total = 10001m, expected excluded, actual included
```

The list has one person, whose income is 10,001. The policy excludes that person
and the filter includes them.

### What the witness includes

A witness is the concrete example in the report. What it shows depends on the
check:

| Check returned by the spec | What the index in the report points to |
| --- | --- |
| `Prove.IsFilterOf` over the same source | The first input where the selection differs. The report can include the total when the prover summarized the decimal sum. |
| [`Prove.IsSubsequenceOf`](list-pipelines.md#raising-a-filter-cutoff) over two filters of the same source | The first lost match. It skips extra matches allowed by the new filter. |

Both apply when the spec returns the check directly.

A spec can also take the record or a matching union case directly. For
example, a sum that subtracts freelance income can fail with
`p = { Name = ""; Incomes = [Freelancer 1m] }`. The
[mixed-income example](../../tests/broken-fsharp/ListExample.fs) also
exercises both union tags and a fractional amount.

#### Size limits for the example

The search for a displayable example covers up to:

- four arguments of these types combined
- eight items per list
- 16 UTF-16 code units per string field

These limits apply only after the proof has failed. They don't limit what the
proof covers. If the solver cannot supply a complete example within the budget,
the report keeps any available lengths and skips replay of those inputs.

### Replaying a list

With `--replay`, the worker process rebuilds the records and lists from the
report. Use it on trusted code only.

Strings need care. Two names displayed as `"Ada"` can be the same string object
or two different objects, and a spec can tell them apart. This one, from the
[same example file](../../tests/broken-fsharp/ListExample.fs), claims that two
people never share one name object:

```csharp
[Prove]
static bool SharedNames(Person[] people)
{
    Prove.Assume(people.Length == 2);
    var a = people[0];
    var b = people[1];
    Prove.Assume(a.Name == "Ada" && a.Incomes.Length == 0 && b.Incomes.Length == 0);
    return !ReferenceEquals(a.Name, b.Name);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/broken-fsharp/ListExample.fs"
[<Prove>]
let sharedNames (people: Person list) =
    Prove.Assume(people.Length = 2)
    let a, b = people.[0], people.[1]
    Prove.Assume(a.Name = "Ada" && a.Incomes.Length = 0 && b.Incomes.Length = 0)
    not (LanguagePrimitives.PhysicalEquality a.Name b.Name)
```

It fails when both names are the same object, and replay confirms that. Replay
uses the string identities the prover chose across records and arguments,
including references to interned literals (string constants, which .NET shares).
It skips distinct empty string identities that the runtime cannot reconstruct.

For a string list containing an unpaired UTF-16 surrogate, the replay data
includes the original code units. The editor builds that string from a
character array because the F# compiler can replace an unpaired surrogate
in a string literal.

For list examples that compare string references, use replay. The editor doesn't
offer an Unquote test draft for them, because writing each name as a literal can
change the result.

### Finding FSharp.Core and drafting a test

Library builds can supply the matching FSharp.Core through the assembly's
`.deps.json` and the local NuGet cache.

For a public Boolean spec, VS Code can [draft an Unquote regression
test](../../vscode/README.md#generate-an-unquote-regression-test) from a
complete supported counterexample. Unquote is an F# assertion library.
