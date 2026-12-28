# How a proof covers every case

A method with one `int` parameter can receive about four billion values. A list
can have any length, and a workflow can receive any number of commands. How can a
check cover all of them without running forever?

This page explains the three ideas behind it, with small numbers. You don't need
them to write your first specs. They help once you check a loop, a recursive
function or a workflow, because there you sometimes have to supply part of the
argument.

## Straight-line code: treat the input as unknown

For code without loops, DotNetProve doesn't try values one by one. It treats `n`
as an unknown number, follows each path through the code, and asks the solver Z3
one question: is there any `n` that reaches this point and breaks the claim?

Take a method that returns `n + 1` and promises a result greater than `n`. The
question becomes "is there an `int` where `n + 1 > n` is false?" There is one,
2,147,483,647, where adding one wraps around to a negative number. The
[tutorial](tutorial/index.md) works through this example.

An unknown value like this is called **symbolic**. You'll see the word in reports
and on other pages.

## Recursion: use the answer for the smaller case

A function that adds the numbers from 1 to `n` calls itself for `n - 1`. To
prove that it returns `n * (n + 1) / 2`, two steps are enough:

1. **The smallest case.** For `n = 0`, the function returns 0, and the formula
   gives 0.
2. **From one case to the next.** Suppose the call for `n - 1` keeps its promise.
   Then adding `n` gives the formula for `n`.

Step 2 covers 1 because 0 is right, 2 because 1 is right, and so on. This way of
reasoning is called **induction**.

It works only if the calls end. A function that called itself forever could
otherwise "prove" anything. So you name a number that gets smaller with each call
and never goes below zero, called a **measure**. Here `n` itself will do:
`Prove.Decreases(n)`.

[Prove a recursive function](topics/recursion.md) has the complete example. It
also limits `n` to 1,000, because larger sums can overflow an `int`. For
some F# functions over a single list, DotNetProve
[finds the measure itself](topics/recursion.md#f-list-induction).

## Loops: say what is true every time round

A loop works the same way. Suppose a loop sets every element of an array to zero.
After three rounds, elements 0, 1 and 2 are zero. In general, before each round,
every element before position `i` is zero.

A statement like that, true every time the loop is about to test its condition,
is called a **loop invariant**. DotNetProve checks that it holds at the start and
that one round keeps it true. When the loop ends, `i` equals the length, so the
invariant says that every element is zero. A measure shows that the loop ends.

[Prove a loop](topics/loops.md) shows how to write both. For some common loops
DotNetProve finds the invariants for you.

## Workflows: say what is true after every command

A workflow is a loop over commands: take the current state, apply a command, get
the next state. The same argument applies. If a rule holds at the start, and no
single command can break it, then it holds after any number of commands.

[Checking business rules](business-rules.md) introduces this with an expense
approval, and [Check a workflow](topics/state-machines.md) covers it in full.

## When the prover gets stuck

These arguments can fail even when your code is right. The prover knows only what
you told it, so it may consider a situation that never occurs. For example, if no
invariant says that a queue holds at most two items, the prover has to consider a
queue of a thousand.

The usual fix is to add the missing fact as an invariant. You aren't asking the
prover to trust you: it checks the added fact as well. See
[loop invariants](topics/loops.md#what-must-hold-after-one-iteration) and
[workflow invariants](topics/workflow-invariants.md).

## Find the page you need

| What do you need to prove? | Start here |
| --- | --- |
| A function eventually returns | [Recursion](topics/recursion.md) or [F# list induction](topics/recursion.md#f-list-induction) |
| Every element meets a rule | [Quantifiers](topics/arrays.md#quantifiers) and [array predicates](topics/arrays.md#array-predicates) |
| A search reaches every vertex or counts connected components | [Graph traversal](topics/prefix-sets-and-grids.md#searching-a-graph) |
| A queue search finds shortest distances from one or more sources | [Grid distances](topics/prefix-sets-and-grids.md#shortest-distances-on-a-grid) |
| A flood fill counts each connected region once | [Binary grids](topics/prefix-sets-and-grids.md#counting-connected-components) |
| A running total stays valid | [Invoice totals](topics/totals.md#invoice-totals), [array folds](topics/totals.md#folds-over-arrays), [list folds](topics/list-pipelines.md) or [record accumulators](topics/totals.md#record-accumulators) |
| A sequence of commands obeys policy | [Order state machines](topics/state-machines.md) |
| Each iteration makes progress | [Loop invariants](topics/loops.md) and [nested loops](topics/loops.md#nested-loops) |
| An update preserves other elements | [Array writes](topics/arrays.md#array-frame-conditions) and [permutations](topics/arrays.md#permutations-of-byte-arrays) |
| A linked list or tree keeps its nodes and order | [Linked lists](topics/linked-lists.md) and [binary trees](topics/binary-trees.md) |

The [quicksort example](examples.md#c-quicksort) combines recursion, bounds on
array writes and a proof that no elements are lost.

## Before you copy an example

The examples on these pages assume the usual
[project settings](specs.md#set-up-contracts): `<Nullable>enable</Nullable>`, and
`CONTRACTS_FULL` in the build that DotNetProve reads. Those that use `Contract`
also need `System.Diagnostics.Contracts`.

Where an example has **C#** and **F#** tabs, choosing one switches every paired
example. Examples for one language only stay visible.
