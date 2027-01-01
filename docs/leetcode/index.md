# LeetCode proofs

How do you prove a solution works for every allowed input? Pick a problem from
[LeetCode 75](study-plan.md) and choose C# or F#. Each walkthrough links
both implementations and their separate proof files.

**All 75 problems have machine-checked proofs of the stated public behavior in C# and F#.**
Each walkthrough lists its input assumptions and the limits of the model.

## Start here

Give three extra candies to the first child in `[2, 5]`. Does tying the
leader count? [Kids With Candies](kids-with-the-greatest-number-of-candies.md)
turns that question into a proof about every child. Replace `>=` with `>`
to see the smallest detail that matters.

| Choose a route | Where to start |
| --- | --- |
| Learn one proof technique at a time | [Five levels with worked examples](learning-path.md) |
| Find a problem by topic or number | [All 75 problems and their input scopes](study-plan.md) |
| Check whether a proof repeats the solution | [How independent is each proof?](proof-independence.md) |
| Run an example on your machine | [Setup and first command](#run-a-proof) |
| Understand a verdict | [Assumptions](#check-the-assumptions) and [results](#read-the-results) |

## Check the assumptions

Compare the [F# House Robber solution](../../examples/algorithms/HouseRobber/Solution.fs)
with its [F# proof](../../examples/algorithms/HouseRobber/Proof.fs).
The solution keeps two totals. The proof builds a table so it can check
any legal selection and reconstruct one that earns the reported payout.
The [C# proof](../../examples/algorithms/HouseRobber/Proof.cs) checks the same two claims.

Each walkthrough lists four details under **What the proof covers**, then ends with a mistake to try.

| Look at | What to check |
| --- | --- |
| **Claim** | Read the named check's result comparison. Does it check the public call, a helper, or only one step? |
| **Inputs** | Compare the bounds with the linked problem. Look for extra requirements such as [distinct grid rows](rotting-oranges.md). |
| **How it checks** | Identify the reference calculation and any library behavior the proof relies on. |
| **Keep in mind** | Look for a change that would invalidate the argument, such as [removing the answer bound](unique-paths.md). |
| **Try a mistake** | Predict which result changes before running the edited solution. |

For House Robber the caller supplies 1–100 amounts between 0 and 400.
The Boolean selection in `UpperBound` belongs to the proof. It ranges over
**every** legal choice. For `[4, 7, 4]`, choosing the end houses forces
the answer to be at least 8. If an assumption excluded that choice,
the comparison with the selected sum alone would allow 7. The separate
table assertion would still catch the mistake. Check the
[strength of each claim](../topics/spec-strength.md) on its own.

Unless stated otherwise, the examples assume ordinary sequential execution,
non-null arrays and strings, successful allocation and enough stack for
recursion. String positions count UTF-16 code units. A tree has no cycles
or shared children. The checks rely on the prover’s [model of .NET](../support.md).
They make no general claim about running time, memory consumption or invalid inputs.

## Choose a first proof

Start with [Reverse Linked List](reverse-linked-list.md) to check the order and identity of the returned nodes.
For a more involved example, [House Robber](house-robber.md) shows how to prove
that a maximum is both achievable and unbeatable.

For loops, compare [Kids With Candies](kids-with-the-greatest-number-of-candies.md#infer-a-correct-prefix),
where the prover derives the entire prefix property, with
[House Robber](house-robber.md#check-the-loop), where the prover connects
two rolling totals to a reference table built in the proof. In
[Close Strings](determine-if-two-strings-are-close.md#check-both-answers)
the proof uses `AsSpan().Count` first on characters and then on the
resulting integer counts.

## Explore the proofs

Compare [two fixed windows](windows-and-prefix-sums.md) to see how counting
vowels differs from summing values. Compare [interval removal](non-overlapping-intervals.md)
with [balloon arrows](minimum-number-of-arrows-to-burst-balloons.md) to see
how one endpoint can change a greedy decision.

For more involved proofs, [Letter Combinations](letter-combinations-of-a-phone-number.md)
checks every one of 4,681 inputs. [Decode String](decode-string.md) proves one
transition over a stack. [Evaluate Division](evaluate-division.md) follows
paths, then [checks rounding separately](rounding-ratios.md).

[Exercises by technique](proof-steps.md) · [How these problems improved the prover](prover-gaps.md)

## Run a proof

Install the [.NET 10 SDK](https://dotnet.microsoft.com/download/dotnet/10.0)
and [DotNetProve](../cli.md#install-as-a-net-tool). The platform packages
include Z3. If you use the portable package, put Z3 on your PATH or set
the `Z3` environment variable to its executable.

```sh
dotnet prove example ReverseList
```

One command checks both C# and F#. It builds the bundled sources in a
temporary directory, so you can run it from any folder. For each language,
look for the runtime result and the proof result.

```text
Checked identity, order, payloads and null termination on 518 reversals.
ReverseList proved at 32, 64 bits — ReversesNodes
```

The first line comes from `Program.cs` running concrete examples. The second
comes from checking `Proof.cs` or `Proof.fs` against the corresponding
compiled solution. The widths refer to the native integer size. An `int`
remains 32 bits in both languages. Every named check must prove at both
widths. A missing or skipped check fails the run.

**Using an older tool?** The installed tool runs the lessons packaged with
its version. To try a newer lesson or use a tool that predates `example`,
[run from source](../cli.md#run-from-source) in the repository root.
Replace `dotnet prove` in any lesson command with
`dotnet run -c Release --project src/DotNetProve --`.

```sh
dotnet run -c Release --project src/DotNetProve -- example ReverseList
```

<a id="run-the-f-collection"></a>
<a id="run-the-c-collection"></a>

## Choose another lesson

List the available project names or use the [study plan](study-plan.md)
to choose a problem. For example, try two [stack problems](proof-steps.md#stacks).

```sh
dotnet prove example --list
dotnet prove example RemoveStars
dotnet prove example AsteroidCollision
```

To run the entire collection in a POSIX shell, stop at the first failed lesson.

```sh
(
    set -e
    lessons=$(dotnet prove example --list)
    for lesson in $lessons; do
        dotnet prove example "$lesson"
    done
)
```

## Check a deliberate fault

Run the original first, then add `--mistake`. The second command prints
the exact edit in each language and applies it to temporary copies.
The proof files stay intact. Some lessons also suggest a separate
experiment you can try by hand.

```sh
dotnet prove example KidsWithCandies
dotnet prove example KidsWithCandies --mistake
```

Each page says which kind of evidence to expect.

- **56 proof exercises** require the named checks to refute the edit in C# and F# at 32 and 64 bits. A skip, missing width or timeout fails the exercise.
- **19 runtime exercises** compare a specific answer before and after the edit in both languages. A crash, unchanged answer or different wrong answer fails the exercise.

A runtime example shows one way an implementation can fail. Only the separate
proof run checks the original claim across the stated domain. See the
[exercise guide](proof-steps.md) for examples of both kinds of mistake.

## Read the results

- **Proved** means the checks cover the stated public behavior and passed at
  both widths. Read each page for the exact guarantees and resource assumptions.
  Some checks use Z3 on symbolic paths. Others interpret compiled code over
  a [complete finite domain](../topics/recursion.md#check-a-small-finite-domain)
  or check an induction rule against the compiled loop. Runtime tests run separately.
- **Partial** means a smaller claim passed and the full argument is still open.
  See [how a partial proof became complete](prover-gaps.md#string-construction).
- **Open** means a required check is missing, skipped, unsupported or timed out.
  A concrete counterexample instead refutes a claim. Keep the input so you can replay it.

The [study plan](https://leetcode.com/studyplan/leetcode-75/) supplies the problems.
These verdicts describe local DotNetProve checks. They make no claim about online judge submissions.
