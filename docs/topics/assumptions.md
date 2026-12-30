# Which assumptions does a proof trust?

An `Assume` tells DotNetProve to consider only the executions where a condition
is true. It runs no check in your program. `Prove.Assume` and `Contract.Assume`
work the same way.

In a spec, that is how you say which inputs the claim is about. In a helper, the
same call can hide an input that breaks the claim. This page shows how to spot
that in a report, and how to fix it.

For external APIs, see how to [approve a reviewed contract](#approve-external-contracts)
for one caller, an assembly or several projects.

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

## Approve external contracts

If several methods read settings through `IConfiguration`, you can review
the providers once and approve the indexer for your assembly. Put this
attribute after the imports and before the type declarations.

```csharp
using Microsoft.Extensions.Configuration;

[assembly: TrustBorrowedReceiver(typeof(IConfiguration), "get_Item", typeof(string))]

static class Settings
{
    public static string? ReadHost([Borrowed] IConfiguration config) => config["Api:Host"];
    public static string? ReadRetries([Borrowed] IConfiguration config) => config["Api:Retries"];
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Requires Microsoft.Extensions.Configuration from Microsoft.AspNetCore.App"
module Settings

open System.Runtime.CompilerServices
open Microsoft.Extensions.Configuration

[<assembly: TrustBorrowedReceiver(typeof<IConfiguration>, "get_Item", typeof<string>)>]
do ()

[<MethodImpl(MethodImplOptions.NoInlining)>]
let readHost ([<Borrowed>] config: IConfiguration) = config["Api:Host"]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let readRetries ([<Borrowed>] config: IConfiguration) = config["Api:Retries"]
```

The rule applies to both callers. It says the getter respects the borrow.
It gives no guarantee that the key exists or that two calls return the same
value. A setter is a separate method named `set_Item`.

Choose the narrowest scope you have reviewed.

| Scope | Declaration |
| --- | --- |
| One caller | Add `[Trusted]` alongside `[AssumeBorrowedReceiver(...)]`. |
| One overload | Use the assembly attribute above. List every parameter type in order. |
| Property getters | `[assembly: TrustBorrowedGetters(typeof(IConfiguration))]` |
| All supported instance members declared on a type | `[assembly: TrustBorrowedReceiver(typeof(IReader))]` |
| Trust the effects and contracts of a named dependency | With `using DotNetProve;`, write `[assembly: Trust(typeof(Remote), Contracts.All)]`. See [what this skips](#trust-a-dependency-at-the-call). |
| Other facts about a type | With `using DotNetProve;`, write `[assembly: Trust(typeof(External), Contracts.OpaqueDeterministic)]`. |

Getter rules use the declared properties. The all-members form can also cover
setters. Use it only for types whose supported members all borrow the receiver
for reading. An assembly or JSON rule alone does not schedule separate
checks of unused implementations. At a borrowed call, the checker still
rejects a write it finds. An unsupported instruction can hide a later write. Review
[unchecked implementations](ownership-transfers.md#trust-one-external-overload),
including any new providers you add.

In F#, use `[<assembly: TrustBorrowedGetters(typeof<IConfiguration>)>]`
followed by `do ()`. Keep ownership functions visible with
`MethodImplOptions.NoInlining`. See the [C#](../../tests/trust-policy/Specs.cs)
and [F#](../../tests/trust-policy/FSharp/Specs.fs) tests.

`[Trusted]` also accepts a typed [value contract](trusted-contracts.md) on
its `[AssumeContract]` witness, or an `[OpaqueDeterministic]` declaration
on a helper or spec. It leaves unrelated assumptions, including a helper's
`Contract.Assume`, open. Callers must still satisfy every `Requires`.
A standalone `[Trusted]` grants no permissions. Approvals on referenced
assemblies do not grant trust to the project under test.

### Share a policy across projects

Save a `dotnet-prove.json` file in the project or repository. The following
rule covers all supported getters declared by `IConfiguration`.

```json
{
  "trust": [
    {
      "type": "Microsoft.Extensions.Configuration.IConfiguration",
      "members": "getters",
      "contracts": ["BorrowedReceiver"]
    }
  ]
}
```

The CLI searches upward from the input assembly directory. VS Code starts
at the project directory. Both use the nearest policy and stop at the Git
root. For both saved and temporary proofs, MCP starts at the original
project and stops at the Git root or server root, whichever comes first.

If you build outside the project tree, pass `--trust-file path` to the CLI
to select the project policy explicitly. Source and file approvals combine.
Use `--trust-file none` to use only source declarations.

Use a fully qualified type name, with `/` for nested types. An optional
`assembly` field selects the expected assembly by simple name. A missing
type produces a warning so different projects can share a file. Ambiguous
types and invalid contracts are errors. For `members`, choose `getters`,
`*` or the exact signature after `::` in a report, such as
`get_Item(String)String`. Names are case-sensitive. For typed witnesses,
`Echo<Int32>(Int32)Int32` approves only that instantiation. Use `*` to
cover all supported members of the type, including other instantiations.

| Fact | What the checker can use |
| --- | --- |
| `*` or `All` | Trust effects and declared contracts for the selected members. Each result is unknown except for declared guarantees. |
| `BorrowedReceiver` | Read-only access to the receiver of a supported virtual or interface call. |
| `AssumeContract` | Approves the typed witness for the selected target. Keep value expressions in C# or F#. |
| `OpaqueDeterministic` | Approves the existing opaque model for supported static scalar or string helpers. The policy can also supply that model for an external method without IL. |
| `Pure`, `Deterministic`, `NoThrow` | Together these approve the opaque model. Purity and determinism alone leave normal return unapproved. |
| `NoThrow`, `NoAlloc` | Can supply missing effects at calls through a typed witness. An opaque call under an allocation check also needs explicit `NoAlloc` approval. |

### Trust a dependency at the call

Use `Contracts.All` when you want to check your caller without following
calls into a named dependency. In C#, put
`[assembly: Trust(typeof(Remote), DotNetProve.Contracts.All)]` before the
type declarations. In F#, write
`[<assembly: Trust(typeof<Remote>, DotNetProve.Contracts.All)>]` followed
by `do ()`. The equivalent policy for a type named `Remote` is

```json
{
  "trust": [
    { "type": "Remote", "members": "*", "contracts": ["*"] }
  ]
}
```

The two wildcards are independent. For example, use `"members": "getters"`
with `"contracts": ["*"]` to limit the rule to property reads. A type-wide
rule also covers supported members added later.

The checker evaluates the arguments, checks the caller's obligations
and continues after the call. At a supported call it trusts normal return
and the effects the caller needs, including absence of allocation, overflow
and writes to borrowed data. It uses declared contracts such as `Ensures`
and still checks `Requires`. Separate checks of the dependency's own
methods are unaffected.

A writable argument can change across the call. Without a declared
`Prove.Modifies` frame, the checker forgets its previous contents before
applying postconditions. A read-only borrow preserves the borrowed data.

Each call gets a fresh unknown result unless a declaration constrains it.
In the [boundary tests](../../tests/trust-policy/Specs.cs),
`Remote.Read(n)` always returns `42` in the
[implementation](../../tests/trust-policy/Library/Library.cs).
The caller cannot prove `Remote.Read(n) == 42` or even
`Remote.Read(n) == Remote.Read(n)`. By contrast, `Remote.Limit(1) >= 0`
follows from its declared postcondition. Calling `Remote.Limit(0)`
still breaks its precondition.

**Use this only when you accept the unchecked effects.** A real write,
allocation or exception inside the dependency can go undetected. For
receiver calls, inspect `uncheckedReceivers`. Use a narrower receiver
rule when you want the checker to inspect available implementations.
Unsupported calls, including direct generic calls without a supported
witness and by-reference signatures, can still be skipped.

### Read the verdict

When every assumption in a successful proof is approved, VS Code shows
**✓ Proven**. Hover for the approved facts. The CLI marks them
`accepted by policy`. One unapproved assumption, even through another
method, keeps the result **Conditional**.

JSON keeps `status: "conditional"` and records `accepted` for each
entry in `assumptions`. To enforce approval in CI, run
`dotnet prove Specs.dll --require-trusted`. To reject even approved
assumptions, use `--require-unconditional` instead. Both modes still
reject unexpected failures and skips.
