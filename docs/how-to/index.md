# Guides

<a id="task-guides"></a>
<a id="topics"></a>

Choose a question about your code. Use a worked example to reproduce a bug
or go straight to the explanation of the check. Choose **C#** or **F#** above
an example to switch the code and fixes together. New to DotNetProve?
[Run your first proof](../get-started/index.md).

[Set up a proof project](#set-up-a-proof-project) · [Use your own code](#use-your-own-code) · [Ask an agent](../agents/prompts.md)

- [Contracts and methods](#contracts-and-methods)
- [Calculations and lists](#calculations-and-lists)
- [Loops and data structures](#loops-and-data-structures)
- [Business rules and workflows](#business-rules-and-workflows)
- [Ownership and shared state](#ownership-and-shared-state)
- [Results and dependencies](#results-and-dependencies)

## Contracts and methods

<a id="properties-of-one-method"></a>
<a id="better-specs-with-less-writing"></a>

| What do you need to check? | Try it | Learn the technique |
| --- | --- | --- |
| A method has no stated guarantees | [Write a spec](../specs.md) | [Discover contracts](../topics/discover-contracts.md) |
| A correct-looking result breaks a rule | [A discount rounds to the wrong cent](check-rounding.md) | [Test spec strength with mutations](../topics/spec-strength.md) |
| A replacement rejects valid inputs | [A stricter stock limit](check-substitution.md) | [Interface contracts and object invariants](../topics/type-contracts.md) |
| An edit changes a calculation | [A raise leaves salaries unchanged](check-raise.md) | [Compare implementations](../topics/compare-implementations.md) |
| A guard must reject invalid input | [A negative count passes validation](check-computation-expressions.md) | [Exceptions and guards](../topics/exceptions.md) |

## Calculations and lists

<a id="follow-a-complete-example"></a>

Follow [one benefits application](../examples.md#benefit-eligibility) from
income records to payment IDs, or try any example on its own.

| What do you need to check? | Try it | Learn the technique |
| --- | --- | --- |
| A fee counts toward a limit | [A withdrawal exceeds the allowance](check-withdrawals.md) | [Integer overflow](../topics/integer-overflow.md) and [running totals](../topics/totals.md) |
| A filter drops an eligible applicant | [An income at the cutoff](check-income.md) | [F# list pipelines](../topics/list-pipelines.md) |
| A payment goes to the wrong person | [Selecting beneficiary IDs](check-beneficiaries.md) | [F# set algebra](../reference/collections.md#f-set-algebra) |
| A query edits its input | [Applications disappear from a HashSet](check-hashset.md) | [Purity, determinism and allocations](../topics/side-effects.md) |

## Loops and data structures

<a id="loops-and-sorting"></a>
<a id="code-that-repeats"></a>
<a id="algorithms-on-linked-data"></a>

| What do you need to check? | Try it | Learn the technique |
| --- | --- | --- |
| Every iteration preserves the result | [A loop misses the last element](prove-a-loop.md) | [Loop invariants and termination](../topics/loops.md) |
| Sorting keeps every occurrence | [A duplicate goes missing](preserve-duplicates.md) | [Array predicates](../topics/arrays.md) |
| A traversal keeps every node | [Reverse Linked List](../leetcode/reverse-linked-list.md) | [Recursive proofs](../topics/recursion.md) and [linked lists](../topics/linked-lists.md) |
| A tree edit keeps the remaining keys | [Delete a node in a BST](../leetcode/delete-node-in-a-bst.md) | [Binary trees](../topics/binary-trees.md) |
| A lookup distinguishes words and prefixes | [Implement Trie](../leetcode/implement-trie.md) | [Prefix sets and grid traversal](../topics/prefix-sets-and-grids.md) |

## Business rules and workflows

<a id="business-rules-and-contracts"></a>
<a id="several-callers-at-once"></a>

Start with [business rules](../business-rules.md) if a rule involves more
than one call. A workflow checks histories of commands. A concurrency
check also considers how the steps of different callers can interleave.

| What do you need to check? | Try it | Learn the technique |
| --- | --- | --- |
| A policy covers every case once | [Approving your own request](../topics/decision-tables.md#write-the-table) | [Decision tables](../topics/decision-tables.md) |
| Can two RulesEngine discounts apply at once? | [Check Microsoft RulesEngine JSON](../business-rules.md#check-microsoft-rulesengine-json) | [Choose the checks](../business-rules.md#choose-the-discount-policy) |
| Which path breaks an external policy? | [Draw the order workflow](../business-rules.md#diagram-a-workflow-and-check-external-rules) | [Bind JSON rules to a transition](../business-rules.md#bind-rules-to-your-code) |
| A retry must preserve payment status | [An unpaid order ships](check-order-history.md) | [State machines](../topics/state-machines.md) and [workflow invariants](../topics/workflow-invariants.md) |
| Two records can refer to one person | [Self-management](check-managers.md) and [expense approval](../business-rules.md#try-the-expense-workflow) | [Track identities](../topics/workflow-identities.md) |
| Two callers compete for the last item | [A reservation race](check-reservations.md) | [Concurrent calls and deadlocks](../concurrency.md) |

## Ownership and shared state

<a id="buffers-and-lifetimes-experimental"></a>

[Editing a draft](check-ownership.md) can change the original through a
shared line. Start there to check isolation in C# or F#. For buffers and
views, the following ownership checks are experimental.

| What could go wrong? | Where to start |
| --- | --- |
| A caller uses a buffer after handing it off | [Ownership transfers](../topics/ownership-transfers.md), [temporary edits](../topics/ownership-transfers.md#lend-a-buffer-for-editing), [storing a buffer](../topics/ownership-transfers.md#move-a-buffer-into-a-field) and [moving a field](../topics/ownership-transfers.md#move-one-field-out) |
| Two edits overlap | [Borrowing array slices](../topics/ownership-transfers.md#borrow-array-elements-and-slices) and [passing a span](borrow-spans.md) |
| A view outlives its storage | [Returning a span](../topics/ownership-transfers.md#return-a-span-tied-to-an-array) and [arena lifetimes](../topics/arena-lifetimes.md) |
| An edit invalidates a borrow | [Lists](borrow-lists.md), [dictionary values](borrow-dictionary-values.md) and [sets](borrow-sets.md) |
| A cursor moves while a view is live | [Iteration](iteration-borrows.md) and [queue or stack items](own-queue-items.md) |
| A buffer comes from one of several collections | [F# lists, maps and sets](borrow-fsharp-collections.md) |

## Results and dependencies

<a id="working-with-results-and-libraries"></a>
<a id="more-tasks"></a>

- **A check is missing or skipped.** [Read the verdict](../concepts/proof-results.md),
  [troubleshoot the run](troubleshooting.md) and check the [CLI commands](cli-cookbook.md).
- **A check fails.** [Replay the counterexample](../topics/replay.md)
  or [save the withdrawal failure as an F# test](check-withdrawals.md#keep-the-counterexample-as-a-regression-test).
- **A check passes unexpectedly.** [Inspect its assumptions](../topics/assumptions.md)
  and [try a mutation](cli-cookbook.md#check-a-spec-with-mutation-testing).
- **A dependency is missing.** [Trust an explicit contract](../topics/trusted-contracts.md)
  or [model the library with a shim](../topics/shims.md).
- **A reviewer needs the implementation alone.** [Export a review branch](../topics/review-branch.md).

## Set up a proof project

[Install the CLI](../cli.md#install-as-a-net-tool) and use annotations from
the same version. For features on the main branch, [run from source](../cli.md#run-from-source).
Choose one command in an empty directory, then work inside `Specs`.

| Language | Create the library | Replace with the guide's code |
| --- | --- | --- |
| C# | `dotnet new classlib -n Specs -f net10.0` | `Class1.cs` |
| F# | `dotnet new classlib -lang F# -n Specs -f net10.0` | `Library.fs` |

Copy [Prove.cs](../../annotations/Prove.cs) or [Prove.fs](../../annotations/Prove.fs)
into `Specs`. C# includes it automatically. For F#, add
`<Compile Include="Prove.fs" />` immediately before the `Library.fs` entry
in `Specs.fsproj`.

In the project file's existing `PropertyGroup`, enable nullable checking and
keep contract calls in the proof build. Update existing entries in place.

```xml
<Nullable>enable</Nullable>
<DefineConstants>$(DefineConstants);CONTRACTS_FULL</DefineConstants>
```

For the F# guides, add this entry to the `ItemGroup` containing `Library.fs`.
It matches the FSharp.Core version used by the list tests. In particular,
the [income guide](check-income.md) relies on the compiler inlining
`List.forall` so the prover can follow the nested income checks.

```xml
<PackageReference Update="FSharp.Core" Version="11.0.101" />
```

Use one guide at a time. Rebuild after each change. The CLI reads the
compiled DLL, so editing a source file alone leaves the previous result intact.

## Use your own code

Write down the rule, who guarantees each input restriction and one
incorrect implementation the rule should catch. For example, a discount
of zero always stays within budget. If customers are owed a specific
percentage, [write a spec](../specs.md) that checks the amount.

For a public method in a sibling project, add a project reference from
`Specs`. For example, to check a C# library called `Store`, run this from
`Specs`.

```sh
dotnet add reference ../Store/Store.csproj
```

Replace the guide's call with a call to the public API and remove the sample
implementation. Keep the implementation DLL beside `Specs.dll`. If the
library declares contracts, enable them in its proof build too and check
that DLL separately. For a state machine, put the spec in the same type or
module as the transition. For loop annotations, edit the loop itself.

Start with the guide's `--only` command, substituting your spec's exact,
case-sensitive name. [Read its verdict](../concepts/proof-results.md).
In a scratch copy, introduce the mistake you identified earlier. Keep
the spec unchanged, rebuild and rerun it. If the spec still passes,
check whether an assumption excludes the failing input or the spec
allows the wrong answer. Restore the implementation before checking
the whole assembly.

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --report json
```

Check that every intended method appears in `checks` and has the expected
width. A missing check, a skip or an unknown result leaves the question
open. Review any warnings even when the command exits successfully.
An expected failure can make `expectationsMet` true while the individual
check still says `refuted`.
