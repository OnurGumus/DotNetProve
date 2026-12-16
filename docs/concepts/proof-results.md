# Read a proof result

Start with the method name, the inputs allowed by its contract and the
target width. A proof that an increment increases its input still allows
adding two. The [counter tutorial](../tutorial/fix-the-counter.md#would-adding-two-pass)
shows how to distinguish those implementations.

## Read each check

The [JSON report](../cli.md#json-reports) has one status per check.
The process exit code tells you whether the results met expectations.
For example, a test marked `ProveFails` can pass by finding a counterexample.

| Status | What to do |
| --- | --- |
| `proved` | Check that the allowed inputs match your requirement and read the dependencies. |
| `refuted` | Inspect the failing input, history or schedule. Check which obligation failed. |
| `conditional` | Review the [dependency model](../cli.md#proof-shims) the result assumes. |
| `bounded` | Keep the reported bound when describing what was checked. |
| `skipped`, `unknown`, `dependency_unproved`, `error` | The claim remains open. Read the diagnostics before relying on it. |

If no check appears, confirm the DLL, the method name and the
[build settings for contracts](../specs.md#set-up-contracts).
Contradictory assumptions can rule out all inputs. Look for
[vacuity diagnostics](../specs.md#checking-for-vacuous-proofs) even on a successful run.

If the verdict surprises you, [troubleshoot the result](../how-to/troubleshooting.md)
before changing the implementation or narrowing the input range.

## Follow the counterexample

In VS Code, click **Failed** above a declaration. Start with the input and
read the selected branch before the failed comparison. For example, a
transfer can fit the daily limit until the fee is included. See how to
[trace the fee and save the failing input](../how-to/check-withdrawals.md#read-the-failing-path-in-vs-code).
The symbolic path uses solver values and debug information. It runs no
application code. A generated test executes one case when you run it.

For a numeric input, work through the failing expression using the same
integer widths as the program. You can [replay a supported failure](../cli.md#replay-counterexamples)
when you trust the code. Replay executes the assembly.

For a workflow, follow each [command from the initial state](../proofs.md#order-state-machines).
For concurrent calls, trace [the workers and their shared state](../mcp.md#check-a-race-and-its-fix)
through each read, write and resumption. A proof for two workers leaves
the three-worker case open.
