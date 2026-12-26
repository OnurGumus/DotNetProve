# Proof basics and glossary

<a id="concepts"></a>

A test of a discount calculation might cover a few totals and customer
tiers. A proof asks whether **any** allowed combination can produce a
discount larger than the total. Both depend on choosing the right question.

Start here for what the checker looks at and the [words these docs
use](#words-used-in-these-docs). Then see [how to read a proof result](proof-results.md)
and [how a proof covers every case](../proofs.md).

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
| Does every invoice line have a valid quantity? | [Elements of a collection](../topics/arrays.md#array-predicates) |
| Can a loop leave part of a buffer untouched? | [The initial state and each iteration](../topics/loops.md) |
| Can an order ship without payment? | [Finite command histories from a chosen state](../topics/state-machines.md) |
| Can a reservation succeed twice? | [Interleavings of a chosen number of workers](../concurrency.md#what-the-proof-covers) |

## Contracts and specs

A **contract** lives on the method. `Contract.Requires` is a promise the caller
makes; `Contract.Ensures` is a promise the method makes back. DotNetProve checks
the method against its own contract, and checks every call it reaches against
the callee's `Requires`. A caller can then use the callee's `Ensures` without
looking at its code.

A **spec** is a separate method marked `[Prove]`. It calls your code and returns
`true` when the claim holds (a `void` spec just has to finish without failing).
`Prove.Assume` limits the inputs it covers. Use a
spec for a claim about several calls or values, or when you'd rather not change
the method. The [tutorial](../tutorial/index.md) builds one of each, and
[Write a spec](../specs.md) covers every kind of check.

## Words used in these docs

| Term | Meaning |
| --- | --- |
| Proof | A check that no allowed input breaks a claim. |
| Counterexample | An allowed input (or command history, or schedule of threads) that breaks a claim. |
| Precondition | What a method needs from its caller: `Contract.Requires`, or a standard guard such as `ArgumentNullException.ThrowIfNull` at the start of the method. |
| Postcondition | What a method promises when it returns: `Contract.Ensures`. |
| Assumption | `Prove.Assume` in a spec: the inputs the spec covers. In a helper it is [taken on trust](../topics/assumptions.md). |
| Obligation | Something a check must establish, such as a callee's precondition at a call. |
| Symbolic | Standing for any value. DotNetProve checks a method with a symbolic `n` instead of trying numbers one by one. |
| Witness | A concrete example that shows something can happen, such as the commands that lead to a state. |
| Invariant | A fact that stays true: at every round of a loop, after every command in a workflow, or whenever an object is used from outside. |
| Induction | A way to cover any number of steps: show that a claim holds at the start, and that one more step can't break it. [More on this](../proofs.md). |
| Measure | A number that gets smaller with every loop iteration or recursive call and never goes below zero. It shows that the code finishes. |
| Quantifier | A claim about every element (`Contract.ForAll`) or at least one element (`Contract.Exists`). |
| Alias | A second reference to the same object. A change through one is visible through the other. |
| Pure | Changes nothing that existed before the call. |
| Opaque | Not looked into. The proof uses only what is stated about a method, never its code. |
| Vacuous proof | A proof that would pass only because the assumptions allow no input at all. DotNetProve [fails such a check](../topics/spec-strength.md#checking-for-vacuous-proofs) with `PROVE004`. |
| Unchecked arithmetic | The C# and F# default: an `int` that goes past `int.MaxValue` wraps around instead of throwing. |
| Width | The size of a native integer (`nint`) that a check assumed: usually 32 or 64 bits. |
| IL | The instructions a .NET compiler writes into a DLL. DotNetProve reads these, not your source. |
| Z3 | The solver DotNetProve asks whether any input breaks a claim. It comes with the tool and the extension on Windows, macOS and Linux (x64 and Arm64; [Linux needs a recent glibc](../cli.md#install-as-a-net-tool)). |
| Shim | A model of a library's behavior that you supply, so calls into it can be checked. |
| MCP server, skill | How an AI agent runs DotNetProve. See [AI agents](../agents/index.md). |

For a look inside the prover, see [how DotNetProve checks its own code](../self-verification.md).
