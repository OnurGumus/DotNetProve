# Troubleshooting

Use this page when a check gives a result you didn't expect, or no result at all.
Start with the exact check, build and input range. Save the original
report before editing the code. A missing check, timeout or skip leaves
the question open: the claim is neither proved nor disproved.

| What happened? | Where to look |
| --- | --- |
| The failing input seems impossible | [Suspected false positive](#suspected-false-positive) |
| No spec matched, or the result looks stale | [Missing checks](#missing-checks) |
| The agent can explain the code but cannot run a check | [Agent setup](#agent-setup) |
| The prover skipped the method or ran out of time | [Unresolved checks](#unresolved-checks) |
| A broken implementation passed | [Unexpected success](#unexpected-success) |

## Suspected false positive

A false positive is a reported failure that can't happen in your real program.
Before you decide that you have one, work through these steps.

### 1. Identify the exact obligation

An obligation is one thing the check must establish, such as a callee's
precondition at a call. Find out which one failed. The
[glossary](../concepts/index.md#words-used-in-these-docs) explains this and other
terms.

Rebuild and [select the spec](cli-cookbook.md#check-one-rule) with `--only` and
`--report json`. In the report, check:

- the signature
- the native width, the size assumed for `nint`: 32 or 64 bits
- the source location
- `problems`, the list of failures

A caller can violate a helper's precondition even if the final result looks right.

### 2. Check the input against the requirement

For example, a price of 39 cents exposes a mistake in the
[discount calculation](check-rounding.md). Assuming whole dollars hides that
mistake. Only add a precondition if the real API requires it, and check that
callers satisfy it.

### 3. Check what the witness represents

The witness is the set of concrete values in the report. It doesn't always describe
a state your program can reach. Three cases need care:

| Case | What to do |
| --- | --- |
| **A loop.** A problem with `underInvariant` can start in a loop state that the input never reaches. | Find a fact that holds initially and after each iteration, then [strengthen the invariant](prove-a-loop.md). |
| **A shim**, a model you supply for a library. | Compare the [model](../topics/shims.md) with the actual dependency. |
| **A race.** | Follow the [reported schedule](../mcp.md#check-a-race-and-its-fix) through the reads, writes and resumptions (the points where an `async` method continues). |

### 4. Reproduce the outcome where possible

For trusted code and a supported static spec, [replay the input](cli-cookbook.md#reproduce-a-failure).
Replay executes the code. The report adds a line such as
`replay #1 confirmed (returned false)`.

| Replay result | What it tells you |
| --- | --- |
| Confirmed | The outcome is the same in .NET, including the exception type when relevant. It cannot confirm the exact throw site. |
| Mismatch | .NET did something else. This warrants investigation. |
| Skipped or inconclusive | No runtime evidence either way. |

Concurrent schedules and loop induction states, the loop states from step 3, cannot
be replayed automatically.

### If the discrepancy persists

Reduce it to the smallest project that still shows it. Then file a
[bug report](https://github.com/OnurGumus/DotNetProve/issues) with:

- the SDK, DotNetProve and Z3 versions
- the build settings, command and width
- the expected behavior and the actual report

Remove private inputs and paths before sharing. Keep the claim open.

Don't mark the spec `ProveFails` to get past the problem. `ProveFails` is for
testing the checker. Using it to accept a suspected false positive could let a
different failure pass CI.

## Missing checks

On the command line, a name that matches nothing gives this line and exit code 1:

```text
FAIL no spec named NoSuch
```

**On the command line**

The CLI reads IL, the compiled instructions in your DLL, and never your source
files.

- Save the source and rebuild.
- Check the DLL path, configuration and target framework.
- Use `-v` to see the assemblies read.
- Remove `--only` to check the available names and casing. Names are case-sensitive.

**Contracts**

Calls such as `Contract.Ensures` can disappear during compilation. Enable
[CONTRACTS_FULL](../specs.md#set-up-contracts) in the project that declares them.
For an explicit spec, verify the annotation and signature.

**MCP, the server that agents use**

- The server builds saved files in Release. Save your changes first.
- Use the path relative to the configured server root, the folder the server
  accepts projects from.
- Specify `framework` for a project that targets several .NET versions.
- For `prove_project`, request the name of the spec that calls the method.
- For a public API without a spec, use [prove_temporary](../mcp.md#check-a-temporary-spec).

## Agent setup

An agent needs two separate things: the skill, which is a folder of instructions,
and the MCP server, which runs the checks.

1. **Check the skill.** `dotnet prove skill` prints a path. Check that the whole
   folder was copied to the [Codex](../agents/codex.md) or
   [Claude Code](../agents/claude-code.md) skills directory.
2. **Check the server.** Verify the MCP registration separately. A server launched
   manually can appear idle because it waits for the client on standard input.
3. **After an upgrade,** refresh the skill copy and reconnect the client.
   [Check the tool list](../mcp.md#connect-a-client) and the executable path.

If the result is empty or a required tool is missing, run the matching
[CLI check](cli-cookbook.md) before drawing a conclusion.

## Unresolved checks

The names below are the `status` values in a [JSON report](../reference/reports.md#json-reports).
In the text report, a skipped check prints `FAIL`, the word `skipped` and the
reason:

```text
FAIL noPayCut (nint 64): skipped: indexing a filtered or unknown list
```

| Status | Meaning | What to do |
| --- | --- | --- |
| `skipped` | The prover met something it can't follow, or reached a limit. | Read the first unsupported operation or limit. Check [supported code](../support.md) and adjust the object limit only if the diagnostic names it. |
| `unknown` | The solver couldn't decide. | If the solver timed out, [retry with a larger budget](cli-cookbook.md#investigate-a-limit). Keep the same claim and inputs. |
| `dependency_unproved` | The check relies on another method's contract or invariant, and that one isn't proved. | Follow the dependency to the failed or skipped check. Resolve that check and rerun the caller. |
| `error` | A failure with no counterexample to show, such as preconditions that no input can satisfy. | Inspect [diagnostics](../reference/reports.md#build-diagnostics). For a missing solver, check [Z3 setup](../cli.md#run-from-source). For contradictory preconditions, find a legitimate input and trace which guard excludes it. |

## Unexpected success

Read [each check's status](../concepts/proof-results.md) even when the process
exits with 0. Check for:

- missing widths
- bounds, meaning a proof that covers only sizes up to a limit
- dependency assumptions, facts taken from other methods or models
- [vacuity warnings](../topics/spec-strength.md#checking-for-vacuous-proofs), which
  point to conditions that rule out no further inputs or assertions that no input reaches

Then test the spec itself. In a scratch copy, try a deliberately wrong
implementation. If adding two passes a counter spec, the spec may promise only that
the result grows. [Express the exact increment](../tutorial/fix-the-counter.md#would-adding-two-pass)
and check both versions again.
