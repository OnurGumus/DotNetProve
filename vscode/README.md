# DotNetProve for VS Code

Can adding one to a nonnegative integer ever make it smaller? DotNetProve finds the one input that breaks this promise and shows it right in your editor.

DotNetProve uses the [Z3 theorem prover](https://github.com/Z3Prover/z3) to check C# and F# Code Contracts across all inputs allowed by your preconditions. When it finds a counterexample, **hover over the squiggle** to see the input. Open **Problems** to jump to the failing line.

## Use with an agent

In a trusted local workspace, open **MCP: List Servers** and select the DotNetProve
server for your folder. Start it to make `prove_project`, `prove_temporary`,
`discover_rules`, `mutate_project`, `mutate_contracts` and `suggest_proof_targets` available.
Builds can execute project targets. Only check projects
and temporary specs you trust.

Try `/dotnet-prove Can two calls lose an update across an await? Show the failing schedule.`
The extension includes the chat skill, [MCP server](https://onurgumus.github.io/DotNetProve/reference/mcp.html)
and solver. These integrations require VS Code with MCP provider and chat skill support.

## Get started

1. Install the [.NET 10 SDK](https://dotnet.microsoft.com/download/dotnet/10.0) or newer. Make sure VS Code can find `dotnet` on PATH.
2. Install **DotNetProve** from Extensions. It includes the prover and Z3 for Windows, macOS and Linux on x64 and Arm64.
3. Open a trusted folder containing an SDK-style `.csproj` or `.fsproj`. Save one of the examples below in a source file compiled by the project.

### C#

```csharp
using System.Diagnostics.Contracts;

public static class Counter
{
    public static int Next(int n)
    {
        Contract.Requires(n >= 0);
        Contract.Ensures(Contract.Result<int>() > n);
        return n + 1;
    }
}
```

### F#

```fsharp
module Counter

open System.Diagnostics.Contracts

let next (n: int) =
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() > n)
    n + 1
```

### Find and fix the overflow

The first contract allows any nonnegative integer. The second promises a larger result. In a default unchecked build, **Fails when n = 2147483647** appears beside `Contract.Ensures`. Adding one wraps to `-2147483648`.

Try replacing `n + 1` with `n`. Pause without saving. Now even `n = 0` breaks the promise. For simple integer inputs DotNetProve asks Z3 to confirm a smaller example. If that fails, it keeps the original example.

The inline text disappears as soon as you edit the file. It never changes your source. When a line has multiple failing inputs, the editor shows one example and a count. Hover over the squiggle or open **Problems** for the full details.

If callers must leave room for one more increment, tighten the precondition.

**C#**

```csharp
Contract.Requires(n >= 0 && n < int.MaxValue);
```

**F#**

```fsharp
Contract.Requires(n >= 0 && n < System.Int32.MaxValue)
```

Save again. The squiggle disappears when the proof succeeds.

### Proof coverage

Run **DotNetProve: Toggle Proof Coverage** in the Command Palette. The extension remembers your choice privately for this workspace and rechecks the project. Changing the `dotnetProve.lineCoverage` setting resets that choice. With automatic checks off, run **DotNetProve: Check Workspace**. Hover over a marked line to see the proof methods, target frameworks and integer widths that reached it.

| Gutter | Meaning |
| --- | --- |
| Green bar | An unconditional check covers every mapped point starting here in each reported build containing that point. |
| Amber diamond | Only some points have coverage, or coverage depends on bounds or assumptions. This includes assumptions accepted by the project's trust policy. |
| Red cross | A diagnostic reports a failing input or an ownership or lifetime violation here. This takes precedence over other results. |
| Grey dot | No successful check covers this point. Hover for any failure or skip in the enclosing method. |

The status bar counts green lines out of lines with visible sequence points in the active file. Standalone `Contract.Requires`, `Contract.Ensures` and separately mapped `Assume` declarations are excluded from the count. Mark code with `ExcludeFromCodeCoverage` to omit it from coverage while keeping proof checks active. A failing declaration still gets a red cross. The status bar also counts covered branch outcomes. Hover over a decision line to see how many outcomes have proof evidence. Outcomes without a source location appear only in the file totals. Hover over the status bar for any unresolved queries about those outcomes. Click the count to turn coverage off. The compiler can combine expressions, omit optimized code or map a multiline statement to its first line. Lines without a mapped point are excluded.

**Ownership and NoEscape** use static dataflow analysis. The hover identifies which analysis checked a line. Green means the analysis checked the operation and the proof succeeded. Static analysis can consider branches that never run. Red can flag a possible escape without a concrete failing input.

**Symbolic path** coverage follows the ordinary symbolic execution of method bodies and directly expanded helpers in the same assembly. A callee’s contract can permit more results than its implementation returns, so a green branch may be unreachable at runtime. Loop coverage includes symbolic paths through the test, body and exit from states allowed by the invariant. Some of these states may be unreachable at runtime. A proved `Ensures` can cover reachable lines of a helper expanded to check the returned value. Coverage can miss contract blocks, specialized checks and summarized calls.

A predicate passed to `Seq.exists` can earn coverage up to the first match. If the F# compiler inlines a helper, the compiled caller may have no link to the original lines. To preserve the call, open `System.Runtime.CompilerServices`, add `[<MethodImpl(MethodImplOptions.NoInlining)>]` to the helper and rebuild.

Coverage tries up to 64 distinct paths per input arrangement. For rune scans it first tries a single UTF-16 code unit. General queries get 50 ms per path and one retry for unanswered paths that could add coverage. The sample and retries share up to 10 seconds, capped at 5 seconds per path. If a query remains undecided, the hover reports that the solver gave no answer within the coverage budget.

Agents can request [line coverage over MCP](https://onurgumus.github.io/DotNetProve/reference/mcp.html#inspect-line-coverage) with `"lineCoverage": true` on `prove_project` or `prove_temporary`. Read `lineCoverage.summary.modules` for line percentages and the highest CRAP score in each module. Use `suggest_proof_targets` with `withMutations: true` to rank uncovered branches and surviving mutations.

Check the actual guarantee in CodeLens. For example, a proof of arithmetic safety can reach a discount calculation even if the discount rate is wrong. Use mutation analysis to see whether your specs detect a change.

### Verified Quick Fixes

In the original example, place the cursor anywhere on the failing `Contract.Ensures` line and press **Ctrl+.** (**Cmd+.** on macOS). Choose **Strengthen precondition** if you want to exclude the overflow input. Comments and blank lines between the contracts are preserved. Review the change with callers in mind. It narrows the method's accepted inputs, including for callers outside this project.

This fix handles simple single-parameter `int` methods with an existing sign check followed by a strict increase or decrease promise. DotNetProve tests a new upper or lower bound in a private copy. It offers the edit only when the method proves across the project's checked targets and no new issues appear there. Applying a fix leaves the document open for review.

### Suggest contracts at the cursor

Press **Ctrl+.** (**Cmd+.** on macOS) inside a C# method or an F# function or member. Choose **Suggest contracts for this method** or **Suggest contracts for this function**. You can also select the enclosing F# module or the current file. This works without a diagnostic and with `dotnetProve.inferContracts` off. Discovery starts when you choose an action and uses unsaved source edits.

Select the guarantees you want to keep. For example, a function that clamps an integer to the range 0 through 100 can offer both bounds separately. Input restrictions start unchecked and stay together with the guarantees that depend on them. Review external callers before accepting a restriction. `NoAlloc`, `NoThrow` and `NoEscape` also start unchecked because they need matching attribute definitions.

DotNetProve checks the combined edit in a private build on every checked target. Review the diff, then choose **Apply** to make one unsaved edit or **Discard** to leave the source alone. Editing the source invalidates the preview. If a declaration spans several lines or cannot be identified, try the file action. Shared sources and incomplete workspace checks allow copying only.

### Discover contracts

Open the Command Palette and run **DotNetProve: Discover Contracts**. This scans C# and F# projects once, including unsaved changes and projects with no proof annotations. It leaves your background checking settings unchanged.

With nullable reference types enabled, `GetItem(int[] items, int index) => items[index]` can yield
`Contract.Requires(index >= 0 && index < items.Length);`.
For `int[]?` or an array with unknown nullability, the condition also checks `items != null` before reading `Length`. Standalone null checks are off by default.
Review the intended input domain. Handling an invalid index in the implementation might suit your callers better.
Discovery checks direct callers in the same assembly and withholds the condition if one cannot be verified. Review external callers separately.

Discovery checks relationships between parameters and results. For example, a method that returns the length of a substring can yield a range check on the start and count, together with a guarantee that the result equals the count.

**Suggested** entries are unverified and allow **Copy** only. They can flag array and list bounds, preconditions of a helper, division or checked arithmetic, including on void methods. They can also suggest result bounds. Review branches, callers and possible return values before accepting a contract. **Refuted** identifies an execution or caller with a counterexample. **Required for proof** points to a loop or recursive call to review. **Incomplete** means the method reached its discovery budget.

For a single target, review lenses appear as results arrive. Partial results stay copy-only until workspace checks complete. Multi-target projects wait for agreement. **Proved** indicates a checked guarantee. A **Safety condition** needs a domain review even after the solver has checked it.

Select a suggestion in the list or click **Review** above a method. **Copy** puts the proposed lines on the clipboard. **Apply** checks the exact edit in a private build and leaves the document unsaved. A guard and the postconditions that depend on it are reviewed together. Editing the source clears the list. Run the command again to refresh it.

The verifier checks `Pure`, `NoAlloc` and exception guarantees independently. **Discover Contracts** can offer `NoThrow` or a complete `Throws` list. The list appears as a single unchecked edit when every target agrees. A proposed precondition is a separate choice. Methods that open an arena scope get the experimental `NoEscape` check instead. A successful proof describes the current implementation within the model. Decide whether future implementations should keep the promise. For example, a method returning a fresh array can qualify for `Pure` while allocating on every call.

### Infer preconditions and postconditions

Enable `dotnetProve.inferContracts` to check eligible static methods even in projects without annotations. This can increase check time and surface additional failures. Click **Suggested contracts** above a method to inspect its proof and the proposed C# or F# clauses. For example, `static int Divide(int n) => 100 / n;` gets a nonzero precondition and an exact result guarantee.

On a simple declaration or its first statement, press **Ctrl+.** (**Cmd+.** on macOS). The extension offers a Quick Fix when the targets agree on the suggestion and the exact edit passes the private proof check. The original failure stays visible until you change the code. Review callers outside the project before narrowing the input domain.

### Check purity

Mark a method with `[Pure]` in C# or `[<Pure>]` in F# from `System.Diagnostics.Contracts`.
DotNetProve flags writes to existing state, including a write in a helper. For example,
`[Pure] public int Read() => ++count;` fails at the increment. Initializing a new array or
object is allowed. Unsupported effects can leave the check skipped.

Turn on `dotnetProve.fsharpPurity` to discover F# projects without proof annotations and
check functions by convention. A record instance counts as an input, so this includes
queries like `meter.Current()` and computed properties. The convention leaves out helpers
marked `[<OpaqueDeterministic>]`. Callers still report the assumption that the helper
is pure, returns normally and gives repeatable results. Use `[<Impure>]` from Prove.fs
to opt out of an inferred check. Other parameterless methods, functions taking `unit`, and functions
returning `unit`, `Task`, `ValueTask` or `Async` are excluded. An explicit `[<Pure>]` still
requests a check. See [purity examples](https://onurgumus.github.io/DotNetProve/topics/side-effects.html#checking-purity).

### Check determinism

Use `[Deterministic]` in C# or `[<Deterministic>]` in F# on a static function.
This checks purity and compares two calls with equal arguments. For example,
`n + Offset` can return different results for the same `n` when a mutable static
`Offset` changes between calls.
[Clock and generator reads](https://onurgumus.github.io/DotNetProve/topics/side-effects.html#clock-readings-and-generated-values)
such as `DateTime.UtcNow` and `Random.Shared.Next()` can vary even within one call.
A successful draw advances the generator and violates purity even if you discard it.
The diagnostic shows what each call read and returned. Pass a recorded value as
an argument to keep it the same in both calls.

### Compare two implementations

Use `[EquivalentTo(nameof(Half))]` in C# or `[<EquivalentTo(nameof half)>]`
in F# to compare two pure static integer functions in the same type or module.
For example, replacing `x / 2` with an arithmetic right shift changes the
result for `x = -1`. The diagnostic shows the input and both results.
DotNetProve checks the reference on every input allowed by the annotated method.

### Check for exceptions

Use `[NoThrow]` or `[<NoThrow>]` to check whether a modeled exception can
escape on an allowed input. For example, integer division can fail even
with a nonzero divisor when `int.MinValue` is divided by `-1`. See the
[exception guide](https://onurgumus.github.io/DotNetProve/topics/exceptions.html#checking-for-exceptions)
for entry guards and helper contracts. On .NET, discovery follows supported
C# `catch` and F# `with` handlers and lists only escaping exceptions.
Native Zero skips ordinary catch handlers, so these checks stay unresolved
on native targets. For [Zero Catch.Run](https://onurgumus.github.io/DotNetProve/topics/exceptions.html#recovering-with-zero-catch.run),
check both the returned error and the fallback value. The extension checks
known synchronous callbacks for each selected runtime. For
[Zero Catch.RunAsync](https://onurgumus.github.io/DotNetProve/topics/exceptions.html#awaiting-zero-catch.runasync),
await the result directly in a static Boolean task spec. WebAssembly
can consume a completed task. Suspension fails the check. Recovering a
throw requires a core library that advertises WebAssembly exception
handling and a host with `try_table` support.
For [cancellation](https://onurgumus.github.io/DotNetProve/topics/exceptions.html#checking-cancellation),
check both states of a fixed token. Returning a canceled task lets
`Catch.RunAsync` read the error on WebAssembly. Awaiting it inside the
callback throws `TaskCanceledException` and requires recovery support.

### Check for integer overflow

Add the project’s C# or F# proof annotations, then mark a method with
`[NoOverflow]` or `[<NoOverflow>]`. For example, `(n + 1) / 2` can wrap at
`int.MaxValue`. The diagnostic points to the addition even though the final
quotient fits. For supported scalar inputs, the proof details show the exact
calculation and the wrapped value. See the [integer overflow guide](https://onurgumus.github.io/DotNetProve/topics/integer-overflow.html)
for the limits of signedness inference in compiled IL.

### Check for vacuous proofs

If no input satisfies the preconditions, the proof fails with `PROVE004`.
For example, `n > 100` and `n < 50` cannot both hold. The Problems panel also
shows warnings for a redundant precondition (`PROVE005`) or an unreachable
assertion (`PROVE006`). A method can still prove with either warning.

### Follow an allocation

If a method marked `[NoAlloc]` or `[<NoAlloc>]` calls a helper that allocates, hover over the allocation for the call chain. Expand the diagnostic in **Problems** to jump to each caller with available debug symbols. If a helper's contract lacks a required allocation guarantee, the check stops at that call.

## Standard .NET argument guards

DotNetProve can discover a project from ordinary argument guards. For example, a method
that starts with `ArgumentException.ThrowIfNullOrEmpty(path)` requires its callers to
provide a nonempty string. When DotNetProve checks a caller, it reports a call that
could pass null or an empty string. The library needs no extra package or annotation.

The checker also recognizes `ArgumentNullException.ThrowIfNull` on objects and
`ArgumentOutOfRangeException.ThrowIfNegative` and `ThrowIfZero` on supported integers.
Use consecutive checks on parameters at method entry. A guard later in the body must
be safe at that point. See the [examples and limits](https://onurgumus.github.io/DotNetProve/how-to/specs.html#argument-guards).

## Zero C# apps and libraries

Open a trusted folder containing a `ZeroCSharp.Sdk` project. Use a .NET SDK that can build the project and make sure NuGet can restore its packages. The same extension checks C# and F# files, including unsaved edits. No separate prover installation is needed. Tested with ZeroCSharp.Sdk 0.22.0.

Try this method inside a Zero C# class. The squiggle points to the array allocation.

```csharp
[NoAlloc]
public static int[] Allocate() => new int[4];
```

DotNetProve reads `ZeroTarget` or `ZeroTargets` from the evaluated project and uses the SDK default when neither is set. It checks compiled IL with the target's zerocore and native integer width. Targets that share both get one proof. A `dotnet` target gets a separate .NET check. Hover over a problem to see the targets, or open **DotNetProve: Show Output** for the selected runtime files.

Proof builds skip native compilation and linking. They cannot verify the final native binary, device behavior or native code called from your project. Keep using the Zero SDK's own build checks too. The extension checks SDK projects and does not run repository proof scripts.

### Check for exceptions

Mark a method or constructor with `[NoThrow]` in C# or a function with `[<NoThrow>]` in F#.
Use the SDK's definition when available. With ZeroCSharp.Sdk 0.25.0, declare
`NoThrowAttribute` in your project. The extension checks the compiled method for
exceptions on allowed inputs. For example, `100 / n` fails at `n = 0` on both
WebAssembly and Linux x64. Guarding that division with a zero check proves it safe.

Use `[Throws(typeof(ArgumentOutOfRangeException))]` or
`[<Throws(typeof<ArgumentOutOfRangeException>)>]` to permit normal returns
and one exact exception type. Repeat the attribute for other allowed types.
The extension reports the first unexpected exception on each modeled path.

Use `[MustThrow(typeof(ArgumentOutOfRangeException))]` or
`[<MustThrow(typeof<ArgumentOutOfRangeException>)>]` to check rejection.
Limit a separate spec to invalid inputs and call the validator. The extension
reports normal returns and exceptions of a different type. Zero checks cover
the compiled IL. Native targets may terminate the program on a throw.

### Check algorithms, workflows and ownership

Version 0.1.48 includes DotNetProve 0.1.33. Use the matching
[C#](https://github.com/OnurGumus/DotNetProve/blob/v0.1.33/annotations/Prove.cs)
or [F#](https://github.com/OnurGumus/DotNetProve/blob/v0.1.33/annotations/Prove.fs) annotations.

- Explore a [radio playlist](https://github.com/OnurGumus/DotNetProve/blob/v0.1.33/tests/radio/Radio.fs) with optional airtimes, a title map and a two-track queue. Use `Reachable` to find a command history that locks a nonempty playlist. Use `mutate_project` to see which rules catch a missing guard.
- Check [F# list pipelines](https://github.com/OnurGumus/DotNetProve/blob/v0.1.33/tests/functions-fsharp/Pipelines.fs) with composed functions and partially applied callbacks. For example, check that a filter removes zero before a map divides by each value.
- Explore [18 C# algorithms](https://github.com/OnurGumus/DotNetProve/tree/v0.1.33/examples/algorithms) with separate specifications. Run five of them with ZeroCSharp using `python3 examples/algorithms/check.py --zero` from the repository root.
- Check F# active patterns and nested `Choice` values. In a counterexample, reuse the same object for matching identity labels such as `#1`.
- Use `StateMachine` to check a [workflow](https://onurgumus.github.io/DotNetProve/topics/state-machines.html#guards-and-data-carrying-states) across command histories. In the [C# 15 union example](https://github.com/OnurGumus/DotNetProve/blob/v0.1.33/tests/histories-data-csharp/Unions.cs), changing the payment guard from `> 0` to `>= 0` lets `Pay(0, true)` followed by `Ship` produce a zero-value shipment.
- Describe a remote call or native method with [`AssumeContract`](https://onurgumus.github.io/DotNetProve/topics/trusted-contracts.html) and prove the code around it. The result names each [assumption](https://onurgumus.github.io/DotNetProve/topics/assumptions.html) it depends on.
- Use `CheckOwnership` on a caller to check [ownership transfers](https://onurgumus.github.io/DotNetProve/topics/ownership-transfers.html). This experimental check can flag a saved view used after its buffer moves.

### Check arena lifetimes with NoEscape

In ZeroCSharp, use `NoEscape` to check [temporary scopes](https://github.com/OnurGumus/DotNetProve/blob/v0.1.33/docs/topics/arena-lifetimes.md#temporary-scopes-in-zerocsharp)
opened with `Temporary.Open()` or F# `temporary { ... }`. Reading an array's length inside
the scope is safe. Reading it after disposal can trigger a diagnostic. Add `CheckOwnership`
to catch use after a move. Run the native SDK checks separately, since a retained F# callback
can allocate a closure before the scope opens.

For [Zero request helpers](https://github.com/OnurGumus/DotNetProve/blob/v0.1.33/docs/topics/arena-lifetimes.md#directly-awaited-zero-request-helpers)
that return `Task<int>`, use a direct C# `await` or F# `let!`.
`NoEscape` flags dropped tasks, deferred waits and references saved in static fields.
Use the checked Zero SDK with request tracking and test faults and cancellation separately.

A string created inside `arena.OpenObjectScope()` can point to reclaimed memory after disposal.
Mark the entry method with `[NoEscape]` in C# or `[<NoEscape>]` in F#. If your project lacks the attribute,
include its definition from [Prove.cs](https://github.com/OnurGumus/DotNetProve/blob/v0.1.33/annotations/Prove.cs)
or [Prove.fs](https://github.com/OnurGumus/DotNetProve/blob/v0.1.33/annotations/Prove.fs).
Compile the F# definition before its callers.

Use a direct `using` or `use` binding. Returning a row string or storing it in a static field can trigger
a diagnostic, even through a helper. Return its length instead, or use `scope.CopyOut(value)` if the previous
allocator outlives the row.

This experimental check covers normal execution under [specific API assumptions](https://onurgumus.github.io/DotNetProve/topics/arena-lifetimes.html).
Keep the required unsafe blocks and runtime guards. A skipped check leaves the lifetime unverified.

## See proof results above a method

Click **✓ Proven · 12 ms** or **✗ Failed · n = 2147483647** above a declaration to open **DotNetProve — Method** in Output. The time covers verification of that method and excludes the project build. The lens reuses the latest check. Clicking it never starts the solver.

For the counter above, click **✗ Failed** to see why the postcondition fails.

```text
Counterexample · symbolic path
  Input             n = 2147483647
  Requires   L7     n >= 0  ✓ assumed
  Expression L9     n + 1
  Values            2147483647 + 1
  Evaluate   L9     2147483647 + 1 = 2147483648
  Overflow   L9     Int32 wraps to -2147483648
  Return     L9     result = -2147483648
  Expression L8     Contract.Result<int>() > n
  Values            (-2147483648) > 2147483647
  Compare    L8     -2147483648 > 2147483647 → false
  Ensures    L8     Contract.Result<int>() > n  ✗ false
```

The path uses the solver's counterexample without running your application.
**Expression** shows the source at a compiler sequence point. **Values**
substitutes known inputs, locals and the return value into simple expressions.
The path can omit **Values** when a name may have changed, for example
after an F# pattern match or a C# call with a `ref` argument. Read the
**Compare** and **Evaluate** steps for the operands.
The following steps show the actual operations on the selected path. Several
operations can share a source location, and optimizations can remove a local
or move its calculation to a later line. Long paths, quantified contracts and
failures under loop invariants may show only the original proof report.
Each target keeps its own results, including Zero C# and Zero F# targets.

**Bounded** shows the maximum span length checked. **Skipped** means the prover could not analyze the method. **Undecided** means the solver returned an unknown result or the method relies on an unproved contract. An **Expected outcome** is a passing negative test such as `[ProveFails]`.

For ordinary .NET projects, the proof uses the native integer width of each target framework’s evaluated `PlatformTarget`. For example, x86 uses 32 bits and x64 uses 64 bits. AnyCPU uses the host process width.

When several targets share a declaration, failures take priority. Click the lens for each project's target, native integer width, time and full result. Methods without a recognizable declaration or a source location may have no lens. Enable VS Code's **Editor: Code Lens** to see lenses. Turn off `dotnetProve.codeLens` to hide just DotNetProve's.

### Generate an Unquote regression test

For a failing public F# Boolean spec marked `[<Prove>]`, put the cursor on the
`let` declaration or the first line of its body. Press **Ctrl+.** (**Cmd+.**
on macOS) and choose **Generate Unquote regression test** for the input and
target you want. The action opens an unsaved F# file. It leaves your projects
and dependencies unchanged.

For example, if a transfer consumes the entire allowance before fees, a
generated test might assert `test <@ global.Transfers.dailyLimit 1 0 1 1 @>`.
It calls the original spec with the counterexample. Add the file to a managed
F# xUnit test project that references the spec assembly and
[Unquote](https://www.nuget.org/packages/Unquote). Run `dotnet test` on trusted
code before and after the fix. Check the proof again to cover the other inputs.
The [withdrawal walkthrough](https://onurgumus.github.io/DotNetProve/how-to/check-withdrawals.html#keep-the-counterexample-as-a-regression-test)
shows the project setup and expected results.

If the action is missing, check these conditions.

- The spec returned `false` with a complete input. A contract violation,
  skipped check or failure under a loop invariant does not qualify.
- Use a public module function with a single-line `let` declaration and
  named arguments. Declare the module explicitly and keep its source and
  compiled names identical. Simple curried parameters and a single tuple work.
  Supported scalar arguments are `bool`, `int`, `uint32`, `int64` and `uint64`.
  The action can also rebuild [short F# lists](https://onurgumus.github.io/DotNetProve/topics/replay.html#f-list-counterexamples)
  with supported scalar or decimal values, records, string fields and nested
  lists of decimal union cases. Records with list fields and their union
  cases can be separate arguments. The action requires the complete structured input
  from the prover. A length alone cannot produce a regression test.
  When a list example compares strings by reference, use `--replay` on
  trusted code. A draft built from string literals could change which
  references are shared, so the editor omits it.
- The proof must be independent of runtime contract rewriting and other
  methods' contract summaries. Choose **Zero dotnet** for a Zero project.
  Native Zero targets can display symbolic paths without F# quotations.

## Inspect a contract at a call

Hover over **Next** in `Counter.Next(n)` or **next** in `Counter.next n` to see the called method's Requires, Ensures and proof status. **Callee · ✓ Proven** means the method meets its contract when its preconditions hold. It does not certify the arguments you supplied.

If a checked caller violates a precondition, DotNetProve underlines a simple argument such as `-1` in `Counter.Next(-1)` or points to the called method. Open the diagnostic's related information to jump to the failing Requires clause.

Hover uses the latest background check, including unsaved previews, and launches no extra solver queries. An ordinary method without a contract can show hovers even if the prover never checked its calls. If the compiled call, source or debug symbols cannot identify a unique match, you may see just the original diagnostic. Turn off `dotnetProve.contractHover` to hide hovers independently.

## Read the proof summary

The **Prove** status bar item shows how many checks proved, failed or were skipped in the latest checks. Each method or specification counts once per project, target framework and native integer width, even if it produces several diagnostics. Click **Prove** for the original output.

A warning explains why a proof was skipped or left undecided. If a skipped determinism check says **contract proved**, callers can still use the contract. The summary distinguishes bounded results, expected failures in test specifications and errors running the check. A result that depends on proof shims appears as **Conditional** and stays out of the proved total.

A [trust policy](https://onurgumus.github.io/DotNetProve/topics/assumptions.html#approve-external-contracts) can approve an external contract for many callers. Once all assumptions are approved, the lens shows **✓ Proven**. Hover to see the accepted facts. Creating, saving or deleting `dotnet-prove.json` triggers a fresh check, including when the policy sits above the open folder in the same repository. JSON reports retain the conditional status and the approval on each assumption.

A [`Contracts.All` rule](https://onurgumus.github.io/DotNetProve/topics/assumptions.html#trust-a-dependency-at-the-call) trusts the named dependency's effects and declared contracts. Checking continues after the call. Each undeclared result is unknown, even when you call the method twice with the same arguments.

For an opaque helper, **Conditional · assumes hash** names the helper even when the proof reaches it through another method. Hover over the lens or open the method details to see the full signature, the assumptions about purity, totality and determinism, and the contracts used.

## Where to look

| What failed | Where DotNetProve points |
| --- | --- |
| A call violates `Contract.Requires` | The call that passes an invalid argument |
| A method breaks `Contract.Ensures` | The promise the method failed to keep |
| An object breaks `Contract.Invariant` | The invariant or the call that needs it |
| A proof was skipped | The method, with a warning explaining what stopped the proof |

A skipped proof or a timeout leaves the result undecided. For a complete log, run **DotNetProve: Show Output**. See the [prover guide](https://github.com/OnurGumus/DotNetProve#readme) for supported types, limitations and examples using [optional proof annotations](https://github.com/OnurGumus/DotNetProve/tree/main/annotations).

### F# console output

The prover recognizes standalone `printf "hello"` and `printfn "n = %A" n` calls with literal text or a single `int` constant, argument or local formatted with `%A`, `%d` or `%i`. Purity checks report console output as a side effect. Other checks assume the output completes without exceptions or changes to program state. Custom printers, computed arguments and other formatting patterns can still cause a skipped proof.

## Fold contracts while reading

Click the fold icon in the editor title bar or run **DotNetProve: Toggle Contract Folding** from the Command Palette. Run it again to show the contracts.

In the active `.cs` or `.fs` file, the first line of each group of standalone `Contract.Requires` and `Contract.Ensures` calls stays visible. Its arrow folds the rest of the group, including comments between the calls. The function's own arrow still folds the entire body. A single one-line contract stays visible.

If VS Code saved a fold from 0.1.2 or 0.1.3 that still covers the function arrow, select the text of that function header (or opening brace) and run **Remove Manual Folding Ranges** once.

Your source stays unchanged. Checks continue while contracts are folded, and failures still appear in **Problems**. Select a problem to jump to the failing contract.

## Use with Guide Coding

[Guide Coding](https://marketplace.visualstudio.com/items?itemName=novian.guide-coding) can explain a counterexample when you choose **Check** on a C# or F# step. Guide sends the current step file’s saved proof summaries to your selected model. Turn off `guide.dotnetProve` to keep checking locally without this integration. Neither extension requires the other.

### Read-only extension API

In a trusted workspace, the active extension `novian.dotnetprove` exports `apiVersion: 1`, `enabled` and two synchronous methods.

- `getReference(topic)` returns built-in help for `overview`, `contracts`, `annotations`, `loops` or `limits`.
- `getProofSnapshot(uri)` returns `{ state, methods }` for a workspace C# or F# source URI. Only `ready` has entries. Each has a project path, target, native integer width, method, one-based line, status and detail. Other states are `pending`, `none`, `unavailable` and `error`. None establishes a proof.

Reads use the latest completed saved check. They never start a build, run Z3 or return preview results.

## Background checks

**Live checking is on by default.** DotNetProve waits 1.5 seconds after your last edit, paste or workspace edit in a C# or F# file. Editing again cancels an obsolete check and clears stale squiggles. Saving, Auto Save and external file changes use the shorter 900 ms delay.

For unsaved edits the extension builds temporary copies in VS Code workspace storage and removes them when the check finishes or is cancelled. Your editor stays unsaved. The file must already belong to a project. Save changes to project files and build settings before checking them. To run checks only on saved files, turn off **DotNetProve › Live Checking**.

DotNetProve looks for contract calls, proof attributes and projects defining `CONTRACTS_FULL`. Any ownership marker on its own selects a project, including a marker on a return value. Adding the attribute definitions in `Prove.cs` alone leaves the project idle. DotNetProve associates source files with the closest matching project directory and tracks compiled inputs from referenced projects after the first build.

On a fresh project, DotNetProve runs `dotnet restore` if `obj/project.assets.json` is missing. This gives Ionide and other language services the references they need. Subsequent checks skip this step while the file exists.

The extension builds a separate Release copy in VS Code workspace storage with `CONTRACTS_FULL` and portable debug symbols enabled. You can leave your project settings unchanged. Restores and builds can download packages and run project targets, so checks require a trusted workspace.

Only one project runs at a time. A periodic scan catches missed changes and leaves unchanged projects idle. Discovery reads up to two directories at a time without asking VS Code to run a recursive search. It skips build outputs, directory symlinks and nested `.claude`, `.codex` and `.worktrees` folders. Open a checkout directly as a workspace folder to check it.

Automatic discovery starts when the workspace root contains a .NET solution, project, C# or F# source, `global.json` or `Directory.Build.*` file. If your projects are all nested, open a C# or F# source or project file to start discovery. **DotNetProve: Check Workspace** forces a check across all workspace folders.

### Faster repeat checks

Hover over **Prove** to see the latest project's build time, verification time and number of solver requests reused. The times exclude the delay after editing or saving. The tooltip marks checks that include unsaved edits.

The extension gives the active project priority. A **cold** build starts a private MSBuild process. A **warm** build reuses that process and still evaluates the project and runs restore. The worker exits after 60 seconds idle or 50 builds. A **standard** build runs `dotnet build` separately, for example when the worker is unavailable or the project uses `Directory.Build.rsp`.

MSBuild reuses up-to-date compilation outputs for saved files. Unsaved previews use separate build outputs. DotNetProve reads the current assemblies on each check and reconstructs the proof questions, including assumptions about called methods. When a solver request matches a previously proved one, the extension can skip that Z3 run. A changed or broken dependency can still invalidate a caller.

The workspace proof cache persists across editor restarts. It stores hashes of successful requests. Counterexamples, skipped proofs and undecided results are checked again. Changes to the prover, bundled Z3, compiler settings or timeout can prevent reuse. Setting a custom `Z3` environment variable disables reuse.

Run **DotNetProve: Clear Proof Cache** to discard the saved hashes for this workspace. Automatic checking starts a fresh pass if enabled. The command leaves build outputs intact.

### Settings

Search for `dotnetProve` in VS Code Settings.

| Setting | Default | Purpose |
| --- | --- | --- |
| `dotnetProve.enabled` | `true` | Turn off for manual checks only |
| `dotnetProve.suggestNullChecks` | false | Include standalone null checks for nullable or unannotated parameters |
| `dotnetProve.suggestBudget` | 1000 ms | Limit speculative discovery per method, including caller checks |
| `dotnetProve.inferContracts` | `false` | Suggest verified preconditions and postconditions for eligible C# and F# methods |
| `dotnetProve.fsharpPurity` | `false` | Check eligible F# functions for side effects without requiring annotations |
| `dotnetProve.codeLens` | `true` | Show clickable proof results above method declarations |
| `dotnetProve.contractHover` | `true` | Show contracts and proof status at calls |
| `dotnetProve.liveChecking` | `true` | Check unsaved edits to existing C# and F# project sources |
| `dotnetProve.liveDelay` | 1500 ms | Wait after the last edit before checking unsaved files |
| `dotnetProve.warmBuild` | `true` | Keep one MSBuild process ready for repeat checks. Turn off to release it after every build. |
| `dotnetProve.proofCache` | `true` | Reuse successful solver answers across saves and restarts |
| `dotnetProve.lineCoverage` | `false` | Show [proof coverage](#proof-coverage) in the gutter and status bar. Adds solver queries. |
| `dotnetProve.inlineCounterexamples` | `true` | Show one failing input beside the affected line. Turn off to keep squiggles and Problems without the extra text. |
| `dotnetProve.restoreMissingAssets` | `true` | Restore missing editor references before checking. Turn off to manage the normal restore yourself. |
| `dotnetProve.delay` | 900 ms | Wait after the last save before checking |
| `dotnetProve.scanInterval` | 120 s | Rescan for changes, or use 0 for file events only |
| `dotnetProve.timeout` | 5 s | Limit each question sent to Z3 |
| `dotnetProve.projectTimeout` | 120 s | Limit the entire build and proof run for one project |

If no diagnostics appear, save your file, run **DotNetProve: Check Workspace** and inspect **DotNetProve: Show Output** for build errors or a missing SDK. Linux requires glibc 2.27 or newer on x64 and 2.38 or newer on Arm64.

[Source code](https://github.com/OnurGumus/DotNetProve) · [Report an issue](https://github.com/OnurGumus/DotNetProve/issues) · [MIT license](https://github.com/OnurGumus/DotNetProve/blob/main/LICENSE)
