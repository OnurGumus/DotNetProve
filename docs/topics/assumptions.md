# Which assumptions does a proof trust?

An `Assume` tells DotNetProve to consider only the executions where a condition
is true. It runs no check in your program. `Prove.Assume` and `Contract.Assume`
work the same way.

In a spec, that is how you say which inputs the claim is about. In a helper, the
same call can hide an input that breaks the claim. This page shows how to spot
that in a report, and how to fix it.

## See a hidden assumption

```csharp
static class Scores
{
    static int Trusted(int score)
    {
        Contract.Assume(score >= 0);
        return score;
    }

    [Prove]
    static bool Hidden(int score) => Trusted(score) >= 0;

    [Prove]
    static bool Stated(int score)
    {
        Prove.Assume(score >= 0);
        return Trusted(score) >= 0;
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

let trusted (score: int) =
    Contract.Assume(score >= 0)
    score

[<Prove>]
let hidden score = trusted score >= 0

[<Prove>]
let stated (score: int) =
    Prove.Assume(score >= 0)
    trusted score >= 0
```

`Hidden` reads as a claim about every score. It is false for `-1`, since
`Trusted(-1)` returns `-1`. DotNetProve never looks at `-1`, because the
`Assume` inside `Trusted` rules it out. The report says so:

```text
ok   Hidden (nint 64): proved (conditional on the Assume in Scores::Trusted IL_0007)
ok   Stated (nint 64): proved
```

**Conditional** means the claim holds if the named assumption is true.
DotNetProve didn't check that part. `IL_0007` is the position of the call in the
compiled method. The [JSON report](../reference/reports.md#assumptions) gives
the source line.

`Stated` has no condition. Its own body says that the claim covers scores from
zero up, and that already implies the `Assume` in `Trusted`.

## Remove a condition

- **State the restriction in the spec's own body**, as `Stated` does, if the
  claim is only meant for those inputs.
- **Replace the helper's `Assume` with `Contract.Requires`.** DotNetProve then
  checks every caller.
- **Check the value at run time** and handle the bad case.

To make a build fail while any proof is conditional, add
[`--require-unconditional`](../cli.md#handle-code-the-prover-cant-follow):

```sh
dotnet prove bin/proof/Specs.dll --require-unconditional
```

`Hidden` then fails with `requires an unconditional proof`, and the exit code
is 1.

## Where the call is matters

A Boolean spec is a `[Prove]` method that returns `bool`. The contract block is
the group of `Contract.Requires` and `Contract.Ensures` calls at the start of a
method.

| Where the `Assume` is | What it does |
| --- | --- |
| Anywhere in a Boolean spec's own body | States which inputs the claim covers. |
| At the start of another checked method, such as `[NoThrow]` | States which inputs that check covers. |
| Inside a contract block | Each caller must establish it, as with `Requires`. |
| After a contract block | Trusted. Proofs that use the contract are conditional too. |
| In a helper, lambda or callback | Trusted, unless DotNetProve can show it holds at each call. |

A counterexample already satisfies every assumption on its path. A failed check
never depends on a trusted `Assume`.

## Special cases

You can skip this section unless a report surprises you.

- **Contradictory assumptions.** If no execution can satisfy a trusted `Assume`,
  any claim about the code after it proves. DotNetProve warns with `PROVE011`.
- **A spec used through its contract.** Callers can't see an `Assume` in that
  spec's body. They become conditional even though the spec itself is `proved`.
- **No answer from the solver.** DotNetProve spends up to 10 seconds on each
  question about an assumption. Without an answer the assumption stays trusted.

### Copied F# helpers

An F# Release build can copy a small helper into the spec, which is called
inlining. The helper's `Assume` is still trusted, and the report adds
`inlined from a helper`. DotNetProve compares the compiled code with the source
file to tell the two apart. Sometimes it can't:

- **The source wasn't found.** Without the PDB (the debug symbols file) and the
  exact source that was compiled, an `Assume` or a precondition is reported as
  `possibly inlined from a helper` if any F# helper with the same kind of call
  could have been copied there. Run the check where you built the project, or
  mark those helpers with `[<MethodImpl(MethodImplOptions.NoInlining)>]`.
- **The source doesn't settle it.** A clause counts as the spec's own if its line
  writes out the type, as in `Contract.Requires`. If the line only names some
  other type's `Requires` or `Assume`, a copied one can't be told apart. It is
  reported as `possibly inlined from a helper` too. The same goes for a helper's
  `raise` before the spec's own `Requires`.
- **The copy is inside another `Assume`.** In `Prove.Assume(small score < 100)`,
  a copied `small` with its own `Assume` can't be told apart from the outer call.
  Both are reported as inlined. Call the helper on a line of its own, or use
  `NoInlining`.

A copied `Contract.Requires` follows
[its own rule](../reference/types-and-nullability.md#small-helpers-with-contracts).

The [C#](../../tests/assumptions/Specs.cs) and
[F#](../../tests/assumptions-fsharp/Specs.fs) tests cover each case.
