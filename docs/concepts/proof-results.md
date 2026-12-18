# Read a proof result

Every result names a method, says whether its claim held, and covers only the
inputs that method's contract or spec allows. Before trusting a **proved**,
check two things:

- **The claim says what you mean.** A proof that an increment makes its input
  larger still lets a method add two. The
  [counter tutorial](../tutorial/fix-the-counter.md#would-adding-two-pass)
  shows the difference.
- **The allowed inputs are the real ones.** A precondition that rules out the
  inputs that break the code makes the proof pass and the bug stay.

Each result also names a **width**, such as `nint 64`: the size of a native
integer (`nint`) the check assumed. It's the size for the process that ran the
check, unless you ask for [both widths](../cli.md#options) with `--widths 32,64`.

## Read each check

The [JSON report](../cli.md#json-reports) has one status per check.
The process exit code tells you whether the results met expectations.
For example, a test marked `ProveFails` can pass by finding a counterexample.

| Status | What to do |
| --- | --- |
| `proved` | No allowed input breaks the claim. Check that the allowed inputs match your requirement, and that the methods it depends on are proved too. |
| `refuted` | An allowed input breaks the claim. Inspect the failing input, history or schedule, and which condition failed. |
| `conditional` | Proved, but only if a [model of a library](../cli.md#proof-shims) you supplied is right. Review that model. |
| `bounded` | Checked only up to a limit, such as a collection length. Keep the limit when you say what was checked. |
| `dependency_unproved` | This method relies on another method's contract, and that method's own check didn't prove. Fix that one first. |
| `skipped`, `unknown`, `error` | The prover couldn't decide. The claim is unchecked: read the diagnostics before relying on it. |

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
