# Export a review branch

You added specs and contracts while working on a change, and your reviewers want
to see only the change. `dotnet prove export` makes a second branch with the
proof code taken out. Your own branch stays as it is.

This page covers [a preview](#preview-the-result), [the export](#create-the-branch)
and its [options](#options), then exactly [what is removed](#what-the-exporter-removes)
and [what to check by hand](#check-before-you-share).

## Preview the result

Suppose your last five commits mix a pricing change, proof specs, an overflow fix,
loop invariants and a performance improvement. Preview what reviewers would see
on a branch called `pricing-review` with the following command.

```sh
dotnet prove export --base origin/main --branch pricing-review --dry-run
```

`--base` is the branch your work will be merged into. `--dry-run` shows the
result without creating anything.

The preview shows each cleaned diff. Commits that contained only specs and
invariants are listed as omitted. For a smaller branch with a pricing change,
specs and an overflow fix, the summary lines look like this, with a diff after
each `keep` line:

```text
  keep bb58fb9113 Add discount
  omit 68fb4776e3 (empty after export)
  keep 684c6e6bc3 Avoid overflow
2 commit(s) to export. No branch created.
```

In the example with five commits, the two that only added specs and invariants
disappear. The other three retain their authors, author dates and messages. Check
the messages too, since they can mention your local proofs.

## Create the branch

Run the export in a **trusted repository**. By default it builds and runs `dotnet test`
on a temporary checkout of the final snapshot. These commands run project code.

```sh
dotnet prove export --base origin/main --branch pricing-review
git log -p origin/main..pricing-review
```

The second command shows the new commits with their diffs, so you can read what
reviewers will see. If the build or the tests fail, the exporter leaves the
branch name available for another attempt.

What to expect:

- Git starts the new branch at the common ancestor of the base and `HEAD`.
- The exporter reads committed snapshots. Changes you haven't committed are not
  included.
- It leaves your branch, index and working files alone, and never pushes.
- It refuses to overwrite an existing branch.
- New commits have new IDs and do not carry the original signatures.
- If every commit becomes empty, no branch is created.

## Options

| Option | Effect |
| --- | --- |
| `--dry-run` | Preview diffs without creating a branch or running builds. The branch name is optional for a preview. |
| `--squash` | Clean only the final snapshot and create one commit. Required for a history with merges. |
| `--message "Fix pricing overflow"` | Set the squash commit message. Defaults to the new branch name. |
| `--project path/to/App.sln` | Choose the solution or project to build and test, relative to the repository root. By default the exporter looks for a single root solution, then a single root C# or F# project. |
| `--no-verify` | Skip the build and tests. Source safety checks still run. |

For example, this exports one commit with a new message.

```sh
dotnet prove export --base origin/main --branch pricing-fix \
  --squash --message "Avoid overflow in the discount calculation" --project src/App.sln
```

## What the exporter removes

The exporter compares each changed UTF-8 `.cs` and `.fs` file with its version at the
branch point, and removes proof code that is new since then:

| Kind | What it recognizes |
| --- | --- |
| Statements | New standalone `Contract.Requires`, `Contract.Ensures`, invariants and proof calls such as `Prove.ReadOnly`. |
| Proof methods | Methods marked `Prove`, `ConcurrentProve`, `ProveFails`, `DecisionTable`, `StateMachine` or `Reachable`. |
| Marks on ordinary methods | Marks such as `NoAlloc`, `NoOverflow`, `NoThrow`, `Throws`, `MustThrow`, `EquivalentTo`, `Deterministic`, `NoEscape`, `SeparateInputs` and F# `Impure`. |
| Ownership marks | `CheckOwnership`, `Owned`, `OwnedElements`, `Borrowed`, `BorrowedMut`, `BorrowedFrom` and `BorrowedMutFrom` on methods, parameters, fields and results. |
| Imports | Unused proof imports. |
| Whole files | New copies of the bundled annotation files, and files that contain only specs in supported containers. |
| Project files | Literal `Compile` entries for omitted files and added `CONTRACTS_FULL` definitions, from changed project, props and targets files. |

An `[Owned]` on a C# type stays, since an ORM (a database mapping library) uses
that name for entity classes.

## Check before you share

Review the preview before sharing. The exporter recognizes proof code by syntax
and names, so some things need your attention.

**It can miss proof code.** Aliases, custom helpers, conditional code and
project-specific configuration can require manual edits. Comments, string
literals, editor settings and tool manifests may still mention the prover. The
exporter warns about common remaining references.

**It stops when a change is ambiguous.** These are the usual reasons:

- You modified an existing contract.
- You marked an existing method as a spec.
- A proof argument calls an unknown function. The exporter recognizes
  `Prove.LengthBetween` and `Prove.AllBetween` inside a proof statement and
  still checks their arguments for side effects.
- An F# file with proof references uses conditional compilation, since inactive
  branches may contain application code.

**It keeps methods it isn't sure about.** The exporter keeps ambiguous methods
for manual review, including overloads of existing C# methods. For F# specs, use
a module function or static method, and annotate the result with `: bool` when
the return expression does not show that it is Boolean.

**It can't check everything for side effects.** It cannot establish that every
property getter or overloaded operator is pure, meaning that it changes nothing.
Removing a proof call that uses one could change what the program does.

Keep runtime validation and ordinary regression tests in the code you share.
