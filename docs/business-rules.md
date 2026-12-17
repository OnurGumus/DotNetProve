# Checking business rules

Can a reviewer approve their own expense after a colleague reopens it?
Checking the current user's role answers only part of the question. The
workflow must also remember who submitted the expense.

| What do you want to know? | Where to start |
| --- | --- |
| Can two policies apply, or can a request fall through? | [Decision tables](specs.md#checking-decision-tables) check coverage, overlap and reachable rows. Return a Boolean comparing the actual answer to policy to check the outcome too. |
| Which rules does the implementation enforce today? | [Discover invariants](specs.md#discovering-business-invariants) on the transition method. Review the starting state, proposed rules and witnesses. |
| Can any sequence violate a stated policy? | [StateMachine](proofs.md#order-state-machines) checks a state, a transition or whether a command has occurred. |
| Can a retry replace the owner or lose track of the balance? | Check [identity preservation and balance equations](proofs.md#identity-retries-and-balances). Verify that a retry keeps the original ID even if other users remain distinct. |
| Can each payment be checked against its own limit? | [Compare state fields](proofs.md#comparing-fields-and-nested-payloads) including amounts in nested records. Check whether a missing payment is allowed. |
| Does induction consider a state the workflow can never reach? | Check the [automatically proved bounds](proofs.md#automatic-bounds-for-workflow-states). If the check still reports a hypothetical predecessor, supply a [checked state predicate](proofs.md#strengthening-a-workflow-with-a-checked-invariant) with `[Invariant]`. |
| Does approval require a particular role or a different person? | Use [command payloads](proofs.md#commands-with-payloads) for roles and [symbolic identities](proofs.md#symbolic-identities) for arbitrary `uint64` users. |
| Can retrying a command cause a second write? | [Track the decision to persist](proofs.md#retries-and-persisted-events). Identical final states can hide duplicate events. |

## Try the expense workflow

From the repository root, use a [matching prover and annotations](cli.md#run-from-source)
with Z3 available. The [F# example](../tests/histories-identities/Orders.fs)
includes a correct transition and a deliberately broken one.

```sh
dotnet build tests/histories-identities -c Release
specs=tests/histories-identities/bin/Release/net10.0/Specs.dll
dotnet run -c Release --project src/DotNetProve -- "$specs" --widths 32,64 \
  --suggest --only apply --suggest-initial initial --suggest-specs --suggest-budget 15000
```

Look for `When Status = Approved, Requester <> Approver.` Discovery describes
what `apply` does today. The spec `separation` checks that approved expenses
have different requester and approver IDs. If reopening an expense replaced
the requester, the original requester could approve it and still pass that
comparison. The spec `preservesRequester` checks that the requester ID
stays the same after submission. Verify both specs without discovery.

```sh
dotnet run -c Release --project src/DotNetProve -- "$specs" --widths 32,64 --only separation
dotnet run -c Release --project src/DotNetProve -- "$specs" --widths 32,64 --only preservesRequester
```

Both specs should report `proved (all finite histories)` for `apply`.
Now run `selfApproval`. It checks the function named `broken` in the same
file. Expect exit code 1.

```sh
dotnet run -c Release --project src/DotNetProve -- "$specs" --widths 32,64 --only selfApproval
```

```text
Submit(UserA) → Reject(UserB) → Reopen(UserC) → Approve(UserA)
```

The faulty transition compares the approver with the person who reopened
the expense. User A can approve their own request because A differs from C.
The report assigns concrete IDs to these labels within each history.
For a C# example, try the [cancelled order that ships without payment](examples.md#order-histories).

## Using an agent

The [dotnet-prove skill](../skills/dotnet-prove/SKILL.md) explains how to
choose and interpret a check. The connected MCP server and the local CLI
can use different prover builds. Check the tools the server actually exposes.

* Call [`discover_rules`](mcp.md#discover-and-verify-a-workflow) with the
  transition name `apply`, the initializer `initial` and `"widths":[32,64]`.
  Read the initial state and review the proposed rules and witnesses.
* For a trusted project with existing specs, use `prove_project`.
  With this repository as the server root, try
  `{"project":"tests/histories-identities/Specs.fsproj","method":"separation","widths":[32,64]}`.
* Use `prove_temporary` for a standalone check against a trusted public API.
  A state machine looks up its transition in the spec's own type or module.
  An external temporary spec cannot select a different module's step by name.
* If a server lacks discovery or width options, use the CLI commands above.
  For “No spec named”, check the project, exact case, annotations and build.
  Retry with the checkout CLI before deciding whether the rule holds.
* Check that every requested method and width has a verdict. An empty list,
  a skip or an unknown result leaves the question open. A counterexample
  can satisfy a test's expected failure. Read each status even when
  `expectationsMet` is true.
