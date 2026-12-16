# Troubleshooting

Start with the exact check, build and input range. Save the original
report before editing the code. A missing check, timeout or skip leaves
the question open.

| What happened? | Where to look |
| --- | --- |
| The failing input seems impossible | [Suspected false positive](#suspected-false-positive) |
| No spec matched, or the result looks stale | [Missing checks](#missing-checks) |
| The agent can explain the code but cannot run a check | [Agent setup](#agent-setup) |
| The prover skipped the method or ran out of time | [Unresolved checks](#unresolved-checks) |
| A broken implementation passed | [Unexpected success](#unexpected-success) |

## Suspected false positive

1. **Identify the exact obligation.** Rebuild and [select the spec](cli-cookbook.md#check-one-rule)
   with `--only` and `--report json`. Check the signature, native width,
   source location and `problems`. A caller can violate a helper's
   precondition even if the final result looks right.
2. **Check the input against the requirement.** For example, a price of
   39 cents exposes a mistake in the [discount calculation](check-rounding.md).
   Assuming whole dollars hides that mistake. Only add a precondition if
   the real API requires it, and check that callers satisfy it.
3. **Check what the witness represents.** A problem with `underInvariant`
   can start in a loop state that the input never reaches. Find a fact that
   holds initially and after each iteration, then [strengthen the invariant](prove-a-loop.md).
   For a shim, compare the [model](../cli.md#proof-shims) with the actual
   dependency. For a race, follow the [reported schedule](../mcp.md#check-a-race-and-its-fix)
   through the reads, writes and resumptions.
4. **Reproduce the outcome where possible.** For trusted code and a supported
   static spec, [replay the input](cli-cookbook.md#reproduce-a-failure).
   Replay executes the code. A confirmation checks the outcome, including
   the exception type when relevant. It cannot confirm the exact throw site.
   A mismatch warrants investigation. A skipped replay gives no runtime
   evidence. Concurrent schedules and loop induction states cannot be replayed
   automatically.

If the discrepancy persists, reduce it to the smallest project that still
shows it. Include the SDK, DotNetProve and Z3 versions, build settings,
command, width, expected behavior and actual report in a
[bug report](https://github.com/OnurGumus/DotNetProve/issues).
Remove private inputs and paths before sharing. Keep the claim open.
`ProveFails` is for testing the checker. Using it to accept a suspected
false positive could let a different failure pass CI.

## Missing checks

- **CLI** reads compiled IL. Save the source, rebuild, and check the DLL
  path, configuration and target framework. Use `-v` to see the assemblies
  read. Remove `--only` to check the available names and casing.
- **Contracts** such as `Contract.Ensures` can disappear during compilation.
  Enable [CONTRACTS_FULL](../specs.md#set-up-contracts) in the project that
  declares them. For an explicit spec, verify the annotation and signature.
- **MCP** builds saved files in Release. Use the path relative to the
  configured server root and specify `framework` for a multi-targeted project.
  For `prove_project`, request the name of the spec that calls the method.
  For a public API without a spec, use [prove_temporary](../mcp.md#check-a-temporary-spec).

## Agent setup

`dotnet prove skill` prints a path. Check that the whole folder was copied
to the [Codex](../agents/codex.md) or [Claude Code](../agents/claude-code.md)
skills directory. Verify the MCP registration separately. A server launched
manually can appear idle because it waits for the client on standard input.

After an upgrade, refresh the skill copy and reconnect the client.
[Check the tool list](../mcp.md#connect-a-client) and the executable path.
If the result is empty or a required tool is missing, run the matching
[CLI check](cli-cookbook.md) before drawing a conclusion.

## Unresolved checks

- **`skipped`** — Read the first unsupported operation or limit. Check
  [supported code](../support.md) and adjust the object limit only if the
  diagnostic names it.
- **`unknown`** — If the solver timed out, [retry with a larger budget](cli-cookbook.md#investigate-a-limit).
  Keep the same claim and inputs.
- **`dependency_unproved`** — Follow the dependency to the failed or skipped
  check. Resolve that check and rerun the caller.
- **`error`** — Inspect [diagnostics](../cli.md#build-diagnostics). For a
  missing solver, check [Z3 setup](../cli.md#run-from-source). For contradictory
  preconditions, find a legitimate input and trace which guard excludes it.

## Unexpected success

Read [each check's status](../concepts/proof-results.md) even when the process
exits with 0. Check for missing widths, bounds, dependency assumptions and
[vacuity warnings](../specs.md#checking-for-vacuous-proofs). In a scratch copy,
try a deliberately wrong implementation. If adding two passes a counter
spec, the spec may promise only that the result grows. [Express the exact
increment](../tutorial/fix-the-counter.md#would-adding-two-pass) and check
both versions again.
