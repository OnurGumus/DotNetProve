# Prompt cookbook

After [setting up your agent](index.md), start with `$dotnet-prove` in Codex
or `/dotnet-prove` in Claude Code. Replace the example names and policies
with yours. Include one case that a plausible but incorrect implementation
would get wrong.

## Check a calculation without editing the project

> Use prove_temporary on Store/Store.csproj. Pricing.Discount should give
> 20% off every nonnegative int total in cents, rounded down. Check the
> exact amount. Include partial dollars and int.MaxValue. Show the spec
> and a failing input if there is one. Leave the files unchanged.

A discount of zero always stays within the total. Look for an independent
[rounding check](../how-to/check-rounding.md) that would reject zero on a
39-cent purchase. The correct discount is 7 cents.

## Check who can change a quote

> Use prove_project on Specs/Specs.fsproj to check NewDraft and
> IsolatedEdit at 32 and 64 bits. Explain how two distinct quotes can
> share a line. Show a quantity that changes on the original when I edit
> the draft. After the fix, verify both checks and their dependencies.

Try this with the [C# or F# ownership guide](../how-to/check-ownership.md).
For C#, use `Specs/Specs.csproj`. Saving the old quantity lets the agent
compare values before and after the edit even when the line is shared.

## Run an existing proof after a change

> Run prove_project for DiscountRoundsDown in Specs/Specs.csproj at native
> widths 32 and 64. List each verdict and any warnings. Then run the
> project's full set of checks and tell me which claims remain open.

Expect two entries for the named method. The width controls native integers.
An ordinary C# `int` stays 32 bits. [Read each status](../concepts/proof-results.md)
even if the run met expectations.

## Choose the next proof to write

> Run suggest_proof_targets on Specs/Specs.csproj at widths 32 and 64
> with withMutations enabled. Pick one method and show the uncovered
> branch or surviving edit, its location and the guarantee the existing
> proof checks. Propose a spec that would detect the mistake. Leave the
> files unchanged.

For [line-by-line evidence](../mcp.md#inspect-line-coverage), ask for
`prove_project` with `lineCoverage` enabled. A proof that a discount never
overflows can cover the line calculating the rate and still miss a wrong rate.

## Check whether a proof catches the wrong cutoff

Try the [mutation examples](../mcp.md#check-specification-strength) in a trusted
DotNetProve checkout.

> In tests/mutation-fsharp/Mutation.fsproj, prove rejectsHighIncome with
> prove_project. Then use mutate_project on eligible at widths 32 and 64.
> When eligible uses < instead of <=, does rejectsHighIncome catch the
> rejection at 10,000? Show how the spec evaluates at that income.
> Repeat mutate_project on exact and explain why cutoff catches the bug.

> In tests/mutation/Mutation.csproj, use mutate_contracts on TwoGuarantees.
> Show which guarantee Receipt and Limit each rely on. Leave the contracts intact.

## Check Microsoft RulesEngine discounts

Try the [discount example](../business-rules.md#check-microsoft-rulesengine-json)
in a trusted checkout.

> Use the checkout's dotnet-prove skill and build the local CLI and
> examples/rules-engine in Release. Check discounts.json against
> Orders.Customer. Every order should get exactly one discount and every
> discount should be possible. Show the failing input and all matches.
> Give the boundary to LargeOrder in a temporary copy and verify each
> result again. Leave the original file unchanged.

## Diagram an order workflow

From a trusted DotNetProve checkout, try the
[order example](../business-rules.md#diagram-a-workflow-and-check-external-rules).
The CLI handles the JSON policy. This prompt also works without an MCP server.

> Read skills/dotnet-prove/SKILL.md and its workflow reference from this
> checkout. Build the local prover and tests/histories in Release. Use
> --workflow with tests/histories/workflow.json at 32 and 64 bits. Repeat
> with a temporary copy targeting Orders::Broken. Save both Mermaid reports
> under out/, show the verdict for each rule and explain the first command
> that lets an unpaid order reach Paid. Leave the sample files unchanged.

Expect all three rules to pass on `Orders::Apply`. On `Orders::Broken`,
`Retry` takes a cancelled order to `Paid`. Both `payment` and
`cancellation` fail. The `validity` rule still holds.

## Investigate an approval workflow

In a trusted DotNetProve checkout, try the [F# expense workflow](../business-rules.md).

> Use discover_rules on apply in tests/histories-identities/Specs.fsproj,
> starting at initial. Can the original requester approve the expense
> after a colleague reopens it? Check separation and preservesRequester
> with prove_project. Then run selfApproval and show who sent each command.

`separation` and `preservesRequester` should prove for `apply`.
`selfApproval` checks `broken`, which lets the requester approve an
expense after someone else reopens it. Ask for the
[command history](../mcp.md#discover-and-verify-a-workflow) if the reply
only lists the discovered rules.

## Investigate a lost update

> In tests/concurrency/Specs.csproj, run prove_project on AsyncLostUpdate.
> Show the starting count, what both workers read and where each resumes.
> Which write loses an increment? Check AsyncAtomic with the same
> two workers and required final count.

Compare the [schedules and verdicts](../mcp.md#check-a-race-and-its-fix).
A sequential call to each worker misses the overlap. Keep the worker count
and shared state explicit when applying this prompt to your own code.

## Challenge a surprising failure

> Show the failing obligation, assumptions, width and symbolic path. Is the
> reported state reachable from the method's inputs? Explain what we can
> check without executing the assembly. Keep the spec and code unchanged.

For trusted code you can separately request [CLI replay](../topics/replay.md).
If the outcome differs, follow the [troubleshooting guide](../how-to/troubleshooting.md)
before changing the claim.
