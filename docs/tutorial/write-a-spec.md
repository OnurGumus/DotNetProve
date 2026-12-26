# Check it with a spec

A contract describes one call: what `Next` needs and what it returns. Some
questions are about more than one call. If `a` is smaller than `b`, is
`Next(a)` still smaller than `Next(b)`? No single contract on `Next` says that.

For a question like this you write a **spec**: a separate method, marked
`[Prove]`, that returns `true` when the claim holds. It reads like a unit test,
but its parameters stand for every possible value rather than ones you picked.

## Add the annotations

`[Prove]` and `Prove.Assume` come from a small file you copy into the project:
[`annotations/Prove.cs`](../../annotations/Prove.cs) for C# or
[`annotations/Prove.fs`](../../annotations/Prove.fs) for F#. Take it from the
release that matches your DotNetProve, for example 0.1.24. In the `Counter`
folder, run the line for your language:

```sh
curl -LO https://raw.githubusercontent.com/OnurGumus/DotNetProve/v0.1.24/annotations/Prove.cs
curl -LO https://raw.githubusercontent.com/OnurGumus/DotNetProve/v0.1.24/annotations/Prove.fs
```

C# compiles `Prove.cs` automatically. F# compiles
files in the order the project lists them, and `Prove.fs` has to come first, so
in `Counter.fsproj` add its line above `Library.fs`:

```xml
<Compile Include="Prove.fs" />
<Compile Include="Library.fs" />
```

## Write the spec

Replace `Class1.cs` or `Library.fs` with this version. `Next` is the exact counter from the
[last step](fix-the-counter.md); the spec is new.

```csharp
using System.Diagnostics.Contracts;

public static class Counter
{
    public static long Next(int n)
    {
        Contract.Requires(n >= 0);
        Contract.Ensures(Contract.Result<long>() == (long)n + 1);
        return (long)n + 1;
    }

    [Prove]
    static bool KeepsOrder(int a, int b)
    {
        Prove.Assume(0 <= a && a < b);
        return Next(a) < Next(b);
    }
}
```

<div class="fs-alt"></div>

```fsharp
module Counter

open System.Diagnostics.Contracts

let next (n: int) =
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int64>() = int64 n + 1L)
    int64 n + 1L

[<Prove>]
let keepsOrder (a: int) (b: int) =
    Prove.Assume(0 <= a && a < b)
    next a < next b
```

`Prove.Assume` limits the inputs the spec covers, the way `Contract.Requires`
does for a method. Here: any pair of `int`s where `a` is zero or more and
smaller than `b`. Check again. In a terminal you'll see:

```text
ok   Next (nint 64): proved [152 ms]
ok   KeepsOrder (nint 64): proved (with the contracts of Counter::Next) [152 ms]
```

`with the contracts of Counter::Next` says how: DotNetProve used `Next`'s
contract in place of its code. The spec's proof therefore leans on `Next`'s own
proof, and holds for any `Next` that keeps the same promise. F# prints the
lowercase names (`next`, `keepsOrder`).

## Leave out part of the assumption

Drop the `0 <= a` part, so the spec covers negative numbers too.

```diff
-        Prove.Assume(0 <= a && a < b);
+        Prove.Assume(a < b);
```

<div class="fs-alt"></div>

```diff
-    Prove.Assume(0 <= a && a < b)
+    Prove.Assume(a < b)
```

Check again.

```text
FAIL KeepsOrder (nint 64): breaks the Requires of Counter::Next at Counter::KeepsOrder IL_000a when a = -2147483522 (0x8000007E), b = 128 (0x80) [127 ms]
```

What fails is the call: a caller must meet the callee's precondition, and with
a negative `a` the spec calls `Next` with a number its `Requires` doesn't allow.
For those inputs DotNetProve stops there and doesn't check the claim at all, so
fix the broken precondition before you read anything into the rest. When a check
breaks more than one thing, it lists each one under the same `FAIL`. In F#, the
names are lowercase and the IL offset differs; the numbers it picks may differ
too. Put `0 <= a` back.

## Contract or spec?

| Use | When | Checked |
| --- | --- | --- |
| A **contract** on the method | The promise is part of the method: callers can rely on it | The method against its `Ensures`; every call DotNetProve checks against its `Requires` |
| A **spec** beside the code | The claim spans several calls or values, or you don't want to change the method | Once, for every input it allows |

Most projects use both: contracts on the methods, and specs for the rules that
connect them.

<a id="where-next"></a>

## Then check your own code

- [Read a proof result](../concepts/proof-results.md) to understand each status and
  what a proof does and doesn't cover.
- [Browse the guides](../how-to/index.md) to fix a rounding error, an overdraft or a race.
- [Write a spec for an existing project](../how-to/index.md#use-your-own-code)
  and [choose a check](../specs.md#choose-a-check) for your rule.
- [Ask an agent](../agents/prompts.md) to check a rule and show you the evidence.
