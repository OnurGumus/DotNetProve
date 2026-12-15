# Concepts

A test of a discount calculation might cover a few totals and customer
tiers. A proof asks whether **any** allowed combination can produce a
discount larger than the total. Both depend on choosing the right question.

## What does the checker know?

DotNetProve reads compiled .NET instructions. It represents inputs with
symbols and asks Z3 whether a path through the code can break your rule.
The [supported model](../support.md#how-proofs-work) explains how the checker
handles arithmetic, library calls, objects and collections.

A precondition becomes an obligation for callers under proof. A
postcondition becomes a guarantee those callers can use. See
[how contracts work together](../specs.md#set-up-contracts) and
[how to read a result](proof-results.md).

## What counts as an input?

| Question | What the proof considers |
| --- | --- |
| Does every invoice line have a valid quantity? | [Elements of a collection](../proofs.md#array-predicates) |
| Can a loop leave part of a buffer untouched? | [The initial state and each iteration](../proofs.md#loop-invariants-and-termination) |
| Can an order ship without payment? | [Finite command histories from a chosen state](../proofs.md#order-state-machines) |
| Can a reservation succeed twice? | [Interleavings of a chosen number of workers](../concurrency.md#what-the-proof-covers) |

For a look inside the prover, see [how DotNetProve checks its own code](../self-verification.md).
