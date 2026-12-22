# Topics

Each page here explains one kind of check from the start: what question it
answers, an example that passes, one that fails, and what is supported.

New to DotNetProve? Do the [tutorial](../tutorial/index.md) first, then read
[Write a spec](../specs.md). To work through a specific bug step by step, pick a
[task guide](../how-to/index.md) instead.

## Code that repeats

| Question | Page |
| --- | --- |
| Does a method that calls itself give the right answer, and does it stop? | [Prove a recursive function](recursion.md) |
| Does a loop do its job for any number of iterations? | [Prove a loop](loops.md) |
| Does every element of an array meet a rule? Did a write leave the others alone? | [Check every element of an array](arrays.md) |
| Can a running total overflow or go below zero? | [Check totals and running sums](totals.md) |
| Do `List.filter`, `List.map` and `List.fold` keep what they should? | [Check F# list pipelines](list-pipelines.md) |

## Business rules and workflows

Start with [Checking business rules](../business-rules.md), which introduces
workflow checks with two complete examples.

| Question | Page |
| --- | --- |
| Can two rules in a policy overlap, or miss a case? | [Check a decision table](decision-tables.md) |
| Can any sequence of commands break a rule? | [Check a workflow](state-machines.md) |
| Why was my workflow check skipped, and what does "hypothetical predecessor" mean? | [Help a workflow proof succeed](workflow-invariants.md) |
| Can the wrong person approve, or a retry change the owner? | [Check who did what in a workflow](workflow-identities.md) |

## Properties of one method

| Question | Page |
| --- | --- |
| Can an exception escape? | [Check which exceptions can escape](exceptions.md) |
| Can a calculation overflow? | [Check for integer overflow](integer-overflow.md) |
| Does the method change something, allocate, or depend on hidden state? | [Check purity, determinism and allocations](side-effects.md) |
| Does an implementation keep the promises of its interface? | [Check interfaces and object invariants](type-contracts.md) |
| Does the new version give the same result as the old one? | [Compare two implementations](compare-implementations.md) |

## Several callers at once

Start with [Checking concurrent calls](../concurrency.md) for races, lost
updates and deadlocks, with threads and with `async` code.

## Better specs with less writing

| Question | Page |
| --- | --- |
| Which contracts could I add to code that has none? | [Discover and infer contracts](discover-contracts.md) |
| What does this proof take on trust? | [Which assumptions does a proof trust?](assumptions.md) |
| Would my specs notice a bug? | [Check that your specs are strong enough](spec-strength.md) |

## Buffers and lifetimes (experimental)

| Question | Page |
| --- | --- |
| Can code keep using a buffer after giving it away? | [Check ownership transfers](ownership-transfers.md) |
| Can memory be used after its arena is released? | [Check arena lifetimes](arena-lifetimes.md) |

## Algorithms on linked data

| Question | Page |
| --- | --- |
| Does reversing, merging or sorting a linked list keep every node? | [Prove linked list algorithms](linked-lists.md) |
| Does an edit to a tree keep its shape and order? | [Prove binary tree algorithms](binary-trees.md) |
| Does a prefix lookup or a flood fill give the right answer? | [Prove prefix set and grid algorithms](prefix-sets-and-grids.md) |

## Working with results and libraries

| Question | Page |
| --- | --- |
| Can I run the failing input in .NET? | [Replay a counterexample](replay.md) |
| How do I check code that calls a method DotNetProve can't read? | [Trust a contract for outside code](trusted-contracts.md) |
| How do I check code that calls a third-party library? | [Model a library with a proof shim](shims.md) |
| How do I share code for review without the proofs? | [Export a review branch](review-branch.md) |
