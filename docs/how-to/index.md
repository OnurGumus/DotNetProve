# Task guides

## Check a method

- [Write a C# or F# spec](../specs.md) for a business rule.
- [Discover contracts](../specs.md#discovering-contracts) in an unannotated assembly or [infer preconditions and postconditions](../specs.md#inferring-contracts).
- [Compare two implementations](../specs.md#comparing-two-implementations) after an optimization.
- Check for [integer overflow](../specs.md#checking-integer-overflow), [writes to existing state](../specs.md#checking-purity) or [allocations](../specs.md#checking-allocations).

## Check a workflow or a race

- [Discover and verify business rules](../business-rules.md), including who can approve a reopened expense.
- [Check whether an order can ship without payment](../proofs.md#order-state-machines).
- [Verify withdrawals and transfers](../examples.md#f-bank) against a daily limit.
- [Check concurrent reservations](../concurrency.md), [lost updates across awaits](../concurrency.md#async-workers) or [deadlocks](../concurrency.md#detecting-deadlocks).

## Check data and loops

- [Validate invoice lines](../proofs.md#invoice-lines-as-records) and [calculate the total](../proofs.md#invoice-totals).
- [Prove a loop invariant](../proofs.md#loop-invariants-and-termination) or [use induction on F# lists](../proofs.md#f-list-induction).
- [Check that quicksort keeps duplicates](../examples.md#c-quicksort).

## Work with a project

- [Replay a counterexample](../cli.md#replay-counterexamples).
- [Model a third-party dependency](../cli.md#proof-shims).
- [Check a temporary spec through MCP](../mcp.md#check-a-temporary-spec).
- [Export a review branch](../cli.md#export-a-review-branch).
