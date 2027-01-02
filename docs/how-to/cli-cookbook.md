# CLI cookbook

This page has ready-made commands for common jobs, with the output to expect. The
recipes follow one small example from a first failure to a CI check, but you can
start at any of them.

[Install the tool](../cli.md#install-as-a-net-tool), then choose a task.
For a complete list of switches and defaults, see the [CLI reference](../cli.md#options).

| I want to… | Start with |
| --- | --- |
| [Check one rule](#check-one-rule) | `--only` and the spec name |
| [Reproduce a failure](#reproduce-a-failure) | `--replay` on trusted code |
| [Draw a workflow and check JSON rules](../business-rules.md#diagram-a-workflow-and-check-external-rules) | `--workflow policy.json` for Markdown with Mermaid, plus `--report json` for structured results |
| [Explore existing code](#explore-existing-code) | `--suggest` for discovery or `--infer` for contract inference |
| [Cover both native integer sizes](#check-both-native-widths) | `--widths 32,64` |
| [Measure proof coverage](../cli.md#proof-coverage-and-crap) | `--coverage` for the assembly or `--diff main --min-line-coverage 90` to check edited lines |
| [Check a spec with mutation testing](#check-a-spec-with-mutation-testing) | `--mutate` and the implementation name |
| [Find which guarantees callers need](#find-which-guarantees-callers-need) | `--mutate-contracts` and the callee name |
| [Investigate a limit](#investigate-a-limit) | `--timeout`, `--budget`, `--jobs` or `--object-limit` |
| [Check a library call](../topics/shims.md) | `--shim Name=model.dll` with a reviewed model |
| [Check the assembly in CI](#check-the-assembly-in-ci) | `--report json` or `--report msbuild` |

## Check one rule

Use the starting version of the [rounding example](check-rounding.md)
in its `Specs` directory. It has two methods. `Discount` calculates 20% off a total
in cents, with a rounding mistake. `DiscountRoundsDown` is the spec that checks the
policy.

These commands use Bash or Zsh. The second line stores the path to the DLL in a
variable named `specs`, which the other recipes reuse. For your own
project, substitute the path to your compiled assembly and the exact,
case-sensitive method name.

```sh
dotnet build -c Release
specs=bin/Release/net10.0/Specs.dll
dotnet prove "$specs" --only DiscountRoundsDown
```

```text
FAIL DiscountRoundsDown (nint 64): returns false at Pricing::DiscountRoundsDown when total = 1216348160 (0x48800000)
```

Choose the spec, not the implementation, to see the failing total. The filter also
includes matching overloads and proof dependencies, the contracts that the spec
relies on. Rebuild after source changes, because the tool reads the DLL.

## Reproduce a failure

There are two ways to look closer at a failure:

- `--report json` gives a symbolic explanation: the steps that lead to the failure,
  worked out without running your code.
- `--replay` executes the compiled spec in a separate process with your
  permissions. Run it only if you trust the assembly and dependencies.

```sh
dotnet prove "$specs" --only DiscountRoundsDown --report json
dotnet prove "$specs" --only DiscountRoundsDown --replay
```

In the JSON, find the failing input in `checks[].problems` and follow its
path in `explanations` when available. On replay, expect this extra line and exit
code 1:

```text
replay #1 confirmed (returned false)
```

A mismatch means .NET did something else with that input. It leaves the original
verdict in place. [Investigate the difference](troubleshooting.md#suspected-false-positive)
before changing your spec.

## Explore existing code

Two options read code you already have and propose contracts for it. Select the
implementation this time. Try the two modes separately.

```sh
dotnet prove "$specs" --only Discount --suggest
dotnet prove "$specs" --only Discount --infer
```

### Discovery

**[Discovery](../topics/discover-contracts.md#discovering-contracts)**, `--suggest`,
looks for properties worth documenting. For the broken discount, the output
includes:

```text
  Proved  [Pure]
  Proved  [NoAlloc]
```

`Pure` means the method changes nothing outside itself, and `NoAlloc` means it
creates no objects. Both are true here. A calculation can avoid writes and
allocations while losing cents, so these lines don't say that the discount is
right.

Review each evidence label, the word at the start of the line, such as `Proved`.
For workflows, [choose the initial state and request draft specs](../business-rules.md#try-the-expense-workflow).

### Inference

**[Inference](../topics/discover-contracts.md#inferring-contracts)**, `--infer`,
tries to find preconditions and postconditions it can verify for eligible methods.
For example, a method returning `100 / n` can yield `n != 0` as a precondition.
Only accept that restriction if callers owe it, meaning that it is their job to
avoid zero. Inference can finish without suggesting a contract for `Discount`.

### Before you continue

Neither mode writes source files. Keep the independent rounding spec.
Apply the [one-line fix](check-rounding.md#keep-the-whole-input-range)
and rebuild. The next two recipes use the fixed version.

## Check both native widths

A native integer, `nint`, has 32 bits in a 32-bit process and 64 bits in a 64-bit
one. By default the tool checks only the size of the process that runs it.

```sh
dotnet build -c Release
dotnet prove "$specs" --only DiscountRoundsDown --widths 32,64
```

Expect `proved` twice after the fix, once per size:

```text
ok   DiscountRoundsDown (nint 32): proved
ok   DiscountRoundsDown (nint 64): proved
```

The setting changes the modeled size of native integers such as `nint`. The
discount still uses 32-bit `int`. Replay works only at the host width, the size used
by the process that runs the tool.

## Check a spec with mutation testing

Would `DiscountRoundsDown` catch a discount of 10% instead of 20%? Mutation testing
answers that. It makes small changes to the implementation, one at a time, and
checks whether your spec notices each one.

After `DiscountRoundsDown` proves, switch `--only` to `Discount`, the method to
change.

```sh
dotnet prove "$specs" --mutate --only Discount
```

Expect `3 mutations: 3 killed`. "Killed" means that the change breaks a spec that
proved before, or the method's own contract. That is what you want.

| Change to `total / 5` | Discount on a 39-cent order | Caught? |
| --- | ---: | --- |
| `total / 4` | 9 | Yes, too large |
| `total / 6` | 6 | Yes, too small |
| `total / 10` | 3 | Yes, too small |

The spec requires 7. In the output, look for `5 -> 10`, which is the last row:
DotNetProve tries `total / 10` in place of `total / 5` inside `Discount`. It does
this during symbolic execution, in its own model of the code. It leaves
`DiscountRoundsDown`, your source and the DLL unchanged.

If a mutation **survived**, the behavior changed and the specs that reach the
method, including through helpers, still proved. Check whether the reported input belongs
to your intended domain, the inputs you care about. See
[how a weak spec misses an income cutoff](../topics/spec-strength.md#checking-spec-strength-with-mutations).

## Find which guarantees callers need

A method's `Contract.Ensures` lines are guarantees that its callers can use. Which
ones do they really depend on? With `--mutate-contracts`, DotNetProve keeps the
calculation intact and rechecks callers without one `Ensures` clause at a time.

The rounding example has no such clauses. Try this
separate [discount example](../../tests/mutation/Discounts.cs) from the
DotNetProve repository root. It already builds with `CONTRACTS_FULL`, the setting
that keeps contract calls in the DLL. The method `TwoGuarantees` promises that the
discount is nonnegative and that it never exceeds the price. Two methods call it,
`Receipt` and `Limit`.

```sh
dotnet build tests/mutation -c Release -o out/discounts
dotnet prove out/discounts/Mutation.dll --mutate-contracts --only TwoGuarantees
```

The output has an entry for each guarantee and ends with a count:

```text
2 contract mutations: 1 preserved, 1 required
```

- **`required`**: both `Receipt` and `Limit` need the guarantee that the discount
  never exceeds the price.
- **`preserved`**: both still prove without the nonnegative guarantee.

Because one guarantee is `preserved`, this example exits with code 1. That doesn't
mean you should delete it. Other callers may still rely on that guarantee. See
[contract mutation limits](../topics/spec-strength.md#limits-of-contract-mutation)
and [mutation reports and exit codes](../reference/reports.md#mutation-reports).

## Investigate a limit

Use these options when a check ran out of time, memory or modeled objects. A query
is one question that DotNetProve sends to its solver, Z3.

| Symptom | Example option | Effect |
| --- | --- | --- |
| A solver query timed out | `--timeout 600` | Allow up to 600 seconds per query. |
| The whole run takes too long | `--budget 60000` | Stop after 60 seconds and report the finished checks. |
| Parallel checks consume too much memory | `--jobs 1` | Run one proof at a time. |
| The report names the object limit | `--object-limit 8` | Allow more [objects or arrays](../reference/objects.md#following-object-references) per type. |
| Discovery ran out of time | `--suggest --suggest-budget 15000` | Give discovery 15,000 milliseconds per method. |

For example, isolate the timed-out check and increase its query budget.

```sh
dotnet prove "$specs" --only DiscountRoundsDown --timeout 600 --jobs 1
```

If the operation itself is unsupported, [check the model](../support.md), which
lists the code the prover can follow. Extra time cannot supply missing behavior.

## Check the assembly in CI

After a successful build, omit `--only` to include the other checks.
Choose JSON for a script or MSBuild diagnostics for file and line numbers.

```sh
dotnet prove "$specs" --widths 32,64 --report json > proof.json
```

```sh
dotnet prove "$specs" --report msbuild
```

The MSBuild format prints errors the way a compiler does, so editors and build
servers can link to the line. Before the fix, the discount example gives this line
(the path is shortened):

```text
Class1.cs(8,9): error PROVE001: DiscountRoundsDown (nint 64): returns false at Pricing::DiscountRoundsDown when total = 1216348160 (0x48800000)
```

Keep the prover's exit code and save the report even on failure.

Exit 0 means expectations were met. That is weaker than "everything was proved": a
checker test marked `ProveFails` can meet its expectation by failing. For a required
full proof, check that each required signature and width appears in
[the report](../reference/reports.md#json-reports) with status `proved`. Add
`--require-unconditional` to fail the run on a
[`conditional` proof](../topics/assumptions.md). Review warnings and dependencies
too.
