# Task guides

Pick a bug to reproduce. Each guide shows a failing check, a fix and
the result to expect when you run it again. To learn about one kind of check in
depth, such as loops or exceptions, go to [Topics](../topics/index.md). Many checks are
[specs](../tutorial/write-a-spec.md), `[Prove]` methods that call the code;
others put a contract or an attribute such as `[CheckOwnership]` on the method
itself, or `[Owned]` on a parameter.
Start with the [tutorial](../tutorial/index.md) if you haven't written one yet,
then [set up a proof project](#set-up-a-proof-project) once for all the guides.

[Set up a proof project](#set-up-a-proof-project) · [CLI cookbook](cli-cookbook.md) · [Ask an agent](../agents/prompts.md) · [Troubleshooting](troubleshooting.md)

## Ownership and shared state

- [Check ownership of a copy](check-ownership.md) · C# and F#<br>
  Editing a draft changes the original quote through a shared line.
- [Catch use after a move](../topics/ownership-transfers.md) · C# and F# · experimental<br>
  A caller keeps using a view after handing the buffer to an `[Owned]` parameter.
- [Lend a buffer for editing](../topics/ownership-transfers.md#lend-a-buffer-for-editing) · C# and F# · experimental<br>
  Use `[BorrowedMut]` for a temporary edit and `[return: Owned]` for a handoff.
- [Move a buffer into a field](../topics/ownership-transfers.md#move-a-buffer-into-a-field) · C# and F# · experimental<br>
  A view returned with `[BorrowedMutFrom]` outlives the buffer it edits.
- [Move one field out](../topics/ownership-transfers.md#move-one-field-out) · C# and F# · experimental<br>
  Send one buffer, keep editing its sibling and refill the empty field.
- [Borrow array elements and slices](../topics/ownership-transfers.md#borrow-array-elements-and-slices) · C# and F# · experimental<br>
  Edit a packet header and payload through separate spans. Catch a one-word overlap.
- [Return a span tied to an array](../topics/ownership-transfers.md#return-a-span-tied-to-an-array) · C# and F# · experimental<br>
  Catch a parser that reads a header after handing off the packet.
- [Pass a span to a helper](borrow-spans.md) · C# and F# · experimental<br>
  Return a narrower slice and check when the parent can resume editing.
- [Keep a borrow within one iteration](iteration-borrows.md) · C# and F# · experimental<br>
  Copy a word before the cursor advances and reuse the buffer on the next pass.
- [Borrow a list across edits](borrow-lists.md) · C# and F# · experimental<br>
  Catch a stale span after adding an item and choose when to take a copy.
- [Borrow a dictionary value](borrow-dictionary-values.md) · C# and F# · experimental<br>
  Keep a number after removing a key and reuse an item when insertion fails.
- [Keep a HashSet cursor after a duplicate](borrow-sets.md) · C# and F# · experimental<br>
  See which branch can keep iterating and when a merge consumes its source.
- [Take a buffer out of a queue or stack](own-queue-items.md) · C# and F# · experimental<br>
  Use `[OwnedElements]` to recover ownership and catch a stale peek.
- [Borrow from F# lists, maps and sets](borrow-fsharp-collections.md) · F# · experimental<br>
  Trace a buffer back to either half of a two-list queue.
- [Keep the original HashSet](check-hashset.md) · C#<br>
  A calculation removes rejected applications from the audit register.
- [Reproduce a reservation race](check-reservations.md) · C#<br>
  Two callers both get the last item.

## Calculations and lists

- [Check a rounding rule](check-rounding.md) · C#<br>
  A discount stays within budget but rounds to the wrong cent.
- [Check a withdrawal limit](check-withdrawals.md) · F#<br>
  A fee takes a transfer over the daily limit.
- [Check an income filter](check-income.md) · F#<br>
  Someone earning exactly 10,000 is left out.
- [Check a salary update](check-raise.md) · F#<br>
  Payroll runs without giving anyone a raise.
- [Select beneficiary IDs](check-beneficiaries.md) · F#<br>
  Ineligible applicants get paid.

## Business rules and contracts

- [Check a spec with mutation testing](cli-cookbook.md#check-a-spec-with-mutation-testing) · C#<br>
  Test whether a spec catches a wrong discount and [find which guarantees callers need](cli-cookbook.md#find-which-guarantees-callers-need).
- [Check a manager assignment](check-managers.md) · F#<br>
  A second record for the same employee allows self-management.
- [Check a computation expression](check-computation-expressions.md) · F#<br>
  A negative count gets past `let!`.
- [Check an implementation against its interface](check-substitution.md) · C#<br>
  A replacement rejects a valid stock count.
- [Check an order history](check-order-history.md) · F#<br>
  A retry lets an unpaid order ship.

## Loops and sorting

- [Prove a loop for every length](prove-a-loop.md) · C#<br>
  A loop misses the last element.
- [Preserve duplicates in a sort](preserve-duplicates.md) · C#<br>
  A sorted result silently loses a duplicate.

## Follow a complete example

For a connected example, follow [one benefits application](../examples.md#benefit-eligibility)
from income records to payment IDs. Each guide also works on its own.

To turn a failing proof into a test, follow the withdrawal guide through
[the symbolic path](check-withdrawals.md#read-the-failing-path-in-vs-code)
and [the generated F# regression test](check-withdrawals.md#keep-the-counterexample-as-a-regression-test).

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

## More tasks

- **Start with unannotated code.** [Discover candidate contracts](../topics/discover-contracts.md#discovering-contracts)
  or [infer preconditions and postconditions](../topics/discover-contracts.md#inferring-contracts).
  Compare each proposed restriction with real callers before adopting it.
- **Review a change.** [Compare two implementations](../topics/compare-implementations.md)
  on the original inputs. Check [overflow](../topics/integer-overflow.md),
  [writes](../topics/side-effects.md#checking-purity) and [allocations](../topics/side-effects.md#checking-allocations) separately.
- **Check an approval policy.** Use a [decision table](../topics/decision-tables.md)
  for gaps and overlaps or [track identities across commands](../business-rules.md)
  when the original requester matters.
- **Investigate a schedule.** Follow [updates across awaits](../concurrency.md#async-workers)
  or [identify a cycle of lock owners](../concurrency.md#detecting-deadlocks).
- **Process a collection.** [Validate invoice lines](../topics/arrays.md#invoice-lines-as-records),
  [calculate a total](../topics/totals.md#invoice-totals) or [use induction on an F# list](../topics/recursion.md#f-list-induction).
- **Investigate a project.** [Run a temporary spec through MCP](../mcp.md#check-a-temporary-spec),
  [replay a counterexample](../topics/replay.md),
  [model a dependency](../topics/shims.md) or [export a review branch](../topics/review-branch.md).
