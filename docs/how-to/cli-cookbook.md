# CLI cookbook

[Install the tool](../cli.md#install-as-a-net-tool), then choose a task.
For a complete list of switches and defaults, see the [CLI reference](../cli.md#options).

| I want to… | Start with |
| --- | --- |
| [Check one rule](#check-one-rule) | `--only` and the spec name |
| [Reproduce a failure](#reproduce-a-failure) | `--replay` on trusted code |
| [Explore existing code](#explore-existing-code) | `--suggest` for discovery or `--infer` for contract inference |
| [Cover both native integer sizes](#check-both-native-widths) | `--widths 32,64` |
| [Check a spec with mutation testing](#check-a-spec-with-mutation-testing) | `--mutate` and the implementation name |
| [Find which guarantees callers need](#find-which-guarantees-callers-need) | `--mutate-contracts` and the callee name |
| [Investigate a limit](#investigate-a-limit) | `--timeout`, `--jobs` or `--object-limit` |
| [Check a library call](../cli.md#proof-shims) | `--shim Name=model.dll` with a reviewed model |
| [Check the assembly in CI](#check-the-assembly-in-ci) | `--report json` or `--report msbuild` |

## Check one rule

Use the starting version of the [rounding example](check-rounding.md)
in its `Specs` directory. These commands use Bash or Zsh. For your own
project, substitute the path to your compiled assembly and the exact,
case-sensitive method name.

```sh
dotnet build -c Release
specs=bin/Release/net10.0/Specs.dll
dotnet prove "$specs" --only DiscountRoundsDown
```

`DiscountRoundsDown` checks the policy. `Discount` implements it. Choose
the spec to see the failing total. The filter also includes matching
overloads and proof dependencies. Rebuild after source changes.

## Reproduce a failure

Use `--report json` for a symbolic explanation of the rounding failure.
Run `--replay` only if you trust the assembly and dependencies. Replay
executes the compiled spec in a separate process with your permissions.

```sh
dotnet prove "$specs" --only DiscountRoundsDown --report json
dotnet prove "$specs" --only DiscountRoundsDown --replay
```

In the JSON, find the failing input in `checks[].problems` and follow its
path in `explanations` when available. Expect `confirmed (returned false)`
on replay and exit code 1. A mismatch leaves the original verdict in place.
[Investigate the difference](troubleshooting.md#suspected-false-positive)
before changing your spec.

## Explore existing code

For discovery, select the implementation. Try the two modes separately.

```sh
dotnet prove "$specs" --only Discount --suggest
dotnet prove "$specs" --only Discount --infer
```

- **[Discovery](../specs.md#discovering-contracts)** looks for properties
  worth documenting. You may see `Pure` and `NoAlloc` even for the broken
  discount. A calculation can avoid writes and allocations while losing cents.
  Review each evidence label. For workflows, [choose the initial state
  and request draft specs](../business-rules.md#try-the-expense-workflow).
- **[Inference](../specs.md#inferring-contracts)** tries to find preconditions
  and postconditions it can verify for eligible methods. For example, a
  method returning `100 / n` can yield `n != 0` as a precondition.
  Only accept that restriction if callers owe it. Inference can finish
  without suggesting a contract for `Discount`.

Neither mode writes source files. Keep the independent rounding spec.
Apply the [one-line fix](check-rounding.md#keep-the-whole-input-range)
and rebuild before continuing.

## Check both native widths

```sh
dotnet build -c Release
dotnet prove "$specs" --only DiscountRoundsDown --widths 32,64
```

Expect `proved` twice after the fix. The setting changes the modeled size
of native integers such as `nint`. The discount still uses 32-bit `int`.
Replay works only at the host width.

## Check a spec with mutation testing

Would `DiscountRoundsDown` catch a discount of 10% instead of 20%?
After `DiscountRoundsDown` proves, switch `--only` to `Discount`.

```sh
dotnet prove "$specs" --mutate --only Discount
```

Look for `5 -> 10`. DotNetProve tries `total / 10` in place of `total / 5`
inside `Discount` during symbolic execution. It leaves `DiscountRoundsDown`,
your source and the DLL unchanged. On a 39-cent order, the modified
`Discount` returns 3 cents. The spec requires 7. It also catches divisors
4 and 6. Expect `3 mutations: 3 killed`.

If a mutation **survived**, the behavior changed and the direct specs
still proved. Check whether the reported input belongs to your intended
domain. See [how a weak spec misses an income cutoff](../specs.md#checking-spec-strength-with-mutations).

## Find which guarantees callers need

With `--mutate-contracts`, DotNetProve keeps the calculation intact and
rechecks callers without one `Ensures` clause at a time.
The rounding example has no such clauses. Try this
separate [discount example](../../tests/mutation/Discounts.cs) from the
DotNetProve repository root. It already builds with `CONTRACTS_FULL`.

```sh
dotnet build tests/mutation -c Release -o out/discounts
dotnet prove out/discounts/Mutation.dll --mutate-contracts --only TwoGuarantees
```

Both `Receipt` and `Limit` need the guarantee that the discount never
exceeds the price (`required`). Both still prove without the nonnegative
guarantee (`preserved`), so this example exits with code 1. Other callers
may still rely on that guarantee. See [contract mutation limits](../specs.md#limits-of-contract-mutation)
and [mutation reports and exit codes](../cli.md#mutation-reports).

## Investigate a limit

| Symptom | Example option | Effect |
| --- | --- | --- |
| A solver query timed out | `--timeout 600` | Allow up to 600 seconds per query. |
| Parallel checks consume too much memory | `--jobs 1` | Run one proof at a time. |
| The report names the object limit | `--object-limit 8` | Allow more [objects or arrays](../support.md#following-object-references) per type. |
| Discovery ran out of time | `--suggest --suggest-budget 15000` | Give discovery 15,000 milliseconds per method. |

For example, isolate the timed-out check and increase its query budget.

```sh
dotnet prove "$specs" --only DiscountRoundsDown --timeout 600 --jobs 1
```

If the operation itself is unsupported, [check the model](../support.md).
Extra time cannot supply missing behavior.

## Check the assembly in CI

After a successful build, omit `--only` to include the other checks.
Choose JSON for a script or MSBuild diagnostics for file and line numbers.

```sh
dotnet prove "$specs" --widths 32,64 --report json > proof.json
```

```sh
dotnet prove "$specs" --report msbuild
```

Keep the prover's exit code and save the report even on failure. Exit 0
means expectations were met. A checker test marked `ProveFails` can meet
its expectation by failing. For a required full proof, check that each
required signature and width appears in [the report](../cli.md#json-reports)
with status `proved`. Review warnings and dependencies too.
