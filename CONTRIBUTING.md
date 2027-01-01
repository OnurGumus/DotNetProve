# Developing DotNetProve

## Tests

Use the .NET 10 SDK or newer. Run `scripts/fetch-z3.sh --host` once to copy
the pinned Z3 into subsequent source builds on a supported platform.
You can also [point the CLI and tests at an existing solver](docs/cli.md#run-from-source)
with `Z3=/path/to/z3` or install `z3` on PATH.

```sh
tests/run.sh            # build and compare the reports for tests and examples
tests/run.sh --update   # after an intended change to the reports
```

The Zero tests include a portable example of the IL generated for exception
handlers. To check the actual C# and F# rewrite too, run
`tests/zero-regions/check.sh /path/to/ZeroCSharp.Sdk.<version>.nupkg`
with a local SDK that supports `ZeroExceptionHandling`. Keep the matching
compiler package for the host in the same feed.

Counterexamples depend on the Z3 version. CI pins `z3-solver==5.5.0.0`.

## Documentation

Use the .NET 10 SDK or newer, Python 3.9+, Node.js 22 with npm and Z3.
Run these commands from the repository root.

```sh
dotnet tool restore
python3 scripts/check-doc-snippets.py
python3 scripts/build-docs.py
python3 -m http.server 8000 --bind 127.0.0.1 --directory output
```

Open [the local site](http://127.0.0.1:8000/). The first script builds the
checkout's prover and checks the [tutorial](docs/tutorial/index.md) in both
languages and the [task guides](docs/how-to/index.md) before and after each fix.
The second builds the guides and the F# annotation reference with
FsLiveDocs, indexes the site with Pagefind and checks local links and fragments.

Edit the landing page in `docs/index.html`. Start each guide with a level-one
heading. Add its path to `SECTIONS` in [the site builder](scripts/build-docs.py)
to set its published URL. Use relative Markdown links so the guides also work
on GitHub. The builder stages the guides and the VS Code README in
`.livedocs/content/`, then regenerates `output/`.

The website publishes related short guides as one page. `CHAPTERS` in the site
builder lists them. The first file has the introduction, and any setup and terms
the chapters share, as in [Borrow from spans and collections](docs/how-to/borrowing.md).
The builder appends the chapters, moves their headings down a level and forwards
their old addresses. The chapters stay separate files for snippet checks and
GitHub readers.

Before adding a short page, look for a combined page it belongs to and add it to
that page's list in `CHAPTERS` and in its introduction. A new LeetCode walkthrough
joins the page for its technique and the [study plan](docs/leetcode/study-plan.md).
Give a guide its own page when it covers a subject from the start.

For each LeetCode walkthrough, keep the [verification summary](docs/leetcode/index.md#check-the-assumptions)
under **What the proof covers**, after the question and the links to both proof
files. Name the main checks and state the result under **Claim**. Compare
**Inputs** with the problem constraints and both specs. Put the reference
calculation and assumptions under **How it checks** and what remains outside the
claim under **Keep in mind**. Describe the edit under **Try a mistake** and name
the check in [the mutation suite](examples/algorithms/check-steps.py) that catches it.
If the suite has no case, say so. When the verdict changes, update the
[overview](docs/leetcode/index.md) and study plan together.

Link each guide under the relevant heading in [Guides](docs/how-to/index.md). The
first section linking to a page determines its sidebar group. The build checks
that each page appears exactly once in the sidebar.

When you move or rename a heading that has been published, add its old address
to `docs/content/moved.json`. The site then forwards old links to the new place.
The link checker fails if a forwarded heading doesn't exist.

### Where a page belongs

| Folder | Purpose |
| --- | --- |
| `docs/tutorial` | A first proof, one step at a time |
| `docs/how-to` | One bug to reproduce and fix, with commands to run |
| `docs/topics` | One kind of check explained from the start, then its limits |
| `docs/leetcode` | [LeetCode 75](docs/leetcode/study-plan.md) walkthroughs with runnable specs and [reproducible gaps](docs/leetcode/prover-gaps.md) |
| `docs/reference` | What is supported, for looking up |

### Writing for readers

Write for a C# or F# developer who has finished the tutorial and has never used
another prover. [Checking business rules](docs/business-rules.md) is a good model.

- Start with the question or bug the page helps with.
- Explain a term in one plain sentence the first time a page uses it. General
  terms also belong in the [glossary](docs/concepts/index.md#words-used-in-these-docs).
- Show the code before you discuss it. If it lives in a test, include a short excerpt.
- Say why a check passes or fails, using one concrete value.
- For a command, explain the options a reader hasn't seen and show the line of
  output to look for. Take output from a real run.
- Put the basic case first. Give edge cases and limits their own headings, and say
  when a reader can skip a section.
- Keep one subject on one page, even a long one. Split a page only when it covers
  unrelated topics.

Name the method under test and the spec that checks it. When a result
changes, show the input, the expected answer and the actual answer.
Distinguish edits the reader makes from changes DotNetProve tries
symbolically. In tooltips, explain what the arguments do and keep
special cases in the guide.

For a task guide with a runnable fix, put the complete starting file in
one C# or F# block and a single replacement in a `diff` block per language.
For a bilingual guide, use the same spec names and make each replacement
match only its own language. Register
the guide's `--only` methods in [the snippet checker](scripts/check-doc-snippets.py).
Give each method a fragment of the expected failure or `None` if it should
already prove. Every listed method must prove after the replacement.

The Docs workflow checks pull requests and publishes successful pushes to
`main` when GitHub Pages uses **GitHub Actions** as its source.

## Checking the prover's own contracts

The **Prove production contracts** CI job runs `tests/run.sh --self` on pull
requests, pushes to `main` and release builds. Packaging waits for it to pass.
The platform test jobs run independently and repeat the check in the full
suite. Run the same command locally to reproduce a failure.

A normal Release build proves a separate build of the same project with `CONTRACTS_FULL`
enabled. Only the normal build runs. A failure or skip stops even `--update`.
The [coverage check](tests/self-coverage.py) requires at least 538 production
methods across the C# and F# assemblies with a proved result at both widths.
Each named dependency must have its own proof at the same width. Register
proof-only reference functions in `references` and [caller checks](tests/self/CallerProofs.cs)
with their expected callee in `callers`. Use full signatures so overloads remain distinct.

Keep pure decisions in [DotNetProve.Core](src/DotNetProve.Core) when they can
be expressed without the interpreter's mutable state. The [IL decoder](src/DotNetProve.Core/IlDecoder.fs)
validates byte streams before the CLI interprets them. The CLI owns interpreter
state, solver processes and diagnostics. Dependencies flow from C# to F#.

When moving a helper, compare its old and new bodies on the original
input domain with contracts erased. Check the compiled signature too.
For example, F# can infer a generic comparison that works for an `int`
caller while the helper itself has no concrete proof. Give that parameter
an explicit type. Use `NoCompilerInlining` on shared helpers when the
proof needs a visible call and record it in `core_dependencies`.
The self-test mutates the F# assembly directly. Use a qualified method
name to check how its contract affects a C# caller.

Use [the caller map](docs/self-verification.md#where-do-uncovered-helpers-run)
to find production uses of helpers that lack a checked caller.

Run `tests/run.sh --usage` to exercise preconditions in the CLI during
the full suite. This builds a temporary CLI with
[caller checks](tests/usage/CallerChecks.cs) in a separate artifacts directory.
A violation fails the run and prints the condition and call stack, including
when the caller caught the exception. The count is the number of distinct
precondition sites reached. Multiple callers of one site count once.

The [closed examples](tests/usage/oracle/Program.cs) run on the host CLR and
through the prover in every self-check. Keep the examples independent of the
host pointer width. A false example must be refuted for returning false.
Keep unsupported cases separate and check the specific reason for each skip.

[ConstantBits](src/DotNetProve.Core/ConstantBits.fs) covers masking, sign extension,
the signed division and remainder guard, and arithmetic right shifts. The contracts
quantify over the inputs within each helper's preconditions. They do not establish
that every caller satisfies those preconditions or that the full IL translation is sound.

Keep the specification independent of the implementation. For example, `Mask` builds
low bits by shifting a one left and subtracting one. Its postcondition shifts all ones
right. Changing the implementation's `w >= 64` to `w > 64` produces a counterexample
at exactly 64, where the CLR masks the shift count to zero.

The prover uses its own constant folder during these proofs. As a separate check,
[the runtime tests](tests/self/Program.cs) compile the same source without contracts
and compare it with `BigInteger` on every pair of words through 8 bits and boundary
values through 64 bits.

[IntegerConversions](src/DotNetProve.Core/IntegerConversions.fs) checks how casts
interpret the input and select the result type, stack width and numeric limits.
The [runtime checks](tests/self/ConversionChecks.cs) use the .NET opcode table
and compare constant resizing and endpoints with `BigInteger`.

[Name rules](src/DotNetProve.Core/TypeNames.fs) check framework identities,
name delimiters and method keys. The [parser](src/DotNetProve/TypeNames.cs) covers the first generic delimiter,
top-level commas and the number, lengths and contents of the parts. The proof
checks each slice and the returned array. Runtime checks also compare each part
with the original parser.

[DecodeRules](src/DotNetProve.Core/DecodeRules.fs) covers fixed operand widths.
[IlOperands](src/DotNetProve.Core/IlOperands.fs) covers switch sizes, instruction
ends, and argument and local slots.
[ControlFlow](src/DotNetProve.Core/ControlFlow.fs) checks relative branch bounds.
[BlockRules](src/DotNetProve.Core/BlockRules.fs) checks loop boundaries and
branch conditions. [ExecutionRules](src/DotNetProve.Core/ExecutionRules.fs)
checks stack slots and classifies comparison operators.
The [decoder checks](tests/self/DecoderChecks.cs)
compare the widths with the runtime's opcode table and exercise malformed inputs.

[MemoryRanges](src/DotNetProve.Core/MemoryRanges.fs) checks field offsets, array
strides, region bounds and decimal store overlap. The array-limits suite
compares the results on 32-bit and 64-bit targets without running allocations.

[ScheduleReduction](src/DotNetProve.Core/ScheduleReduction.fs) checks when two field
accesses commute and which workers may be deferred. The runtime checks compare
byte sets and enumerate eligible worker masks. The full suite also compares
the reduced search with explicit worker orderings.

See the [self-verification notes](docs/self-verification.md) for proof boundaries,
mutation checks and issues found during the trials.

## Maintaining the agent skill

When changing a user-facing feature, check how it affects the
[shared skill](skills/dotnet-prove/SKILL.md) for Claude Code and Codex.

- Would an agent recognize a new kind of request? Update the skill description
  if a new check adds a reason to invoke it.
- Would the agent choose a different annotation, command or interpretation
  of the result? Update the relevant step and link to the detailed guide in
  `docs/`. Internal refactors usually need no skill edit.
- If an example changes, build it with the matching file from `annotations/`
  and run the local prover. Check both the good implementation and the
  faulty variant described in the example. Confirm the failure is a real
  counterexample to the intended property.

To try skill edits in other projects on macOS or Linux, link the checkout's
skill into both agents' folders once, from the root of a trusted checkout. The
links follow the checkout, and an existing skill or link is left alone.

```sh
for dir in "$HOME/.agents/skills" "$HOME/.claude/skills"; do
  mkdir -p "$dir"
  if [ ! -e "$dir/dotnet-prove" ] && [ ! -L "$dir/dotnet-prove" ]; then
    ln -s "$PWD/skills/dotnet-prove" "$dir/dotnet-prove"
  fi
done
```

## Releasing

Set `<Version>` in `src/DotNetProve/DotNetProve.csproj`, then push a tag `v<version>`. The release
workflow runs the tests, packs every package and pushes it to nuget.org through trusted publishing.
The nuget.org policy names this repository and `release.yml`, so no API key is stored.

The same tag publishes `DotNetProve.Annotations` and `DotNetProve.MSBuild`
after NuGet serves the matching tool. To check them locally, pack the tool
into `packages`, run `python3 scripts/pack-integrations.py packages`, then
`python3 tests/build-packages.py packages`. The test restores fresh C# and
F# projects from the local feed and checks both passing and failing builds.

## Origin

The engine began as `scripts/prove` in [zero-csharp](https://github.com/OnurGumus/zero-csharp),
which uses it to prove its core library. Development moved here after zero-csharp PR #538.
