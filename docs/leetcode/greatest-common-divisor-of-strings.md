# 1071. Greatest Common Divisor of Strings

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · Array and string · [Problem](https://leetcode.com/problems/greatest-common-divisor-of-strings/)

Both `"AB"` and `"ABAB"` repeat to form `"ABABABAB"` and `"ABAB"`.
How do you prove that the solution returns the longer answer? Start by
separating two questions. Does the returned block work? Can any longer block work?

[C# solution](../../examples/algorithms/GcdOfStrings/Solution.cs) · [C# proof](../../examples/algorithms/GcdOfStrings/Proof.cs) · [F# solution](../../examples/algorithms/GcdOfStrings/Solution.fs) · [F# proof](../../examples/algorithms/GcdOfStrings/Proof.fs) · [Runtime tests](../../examples/algorithms/GcdOfStrings/Program.cs)

- **Inputs** — Two strings of 1–1,000 characters each, including characters outside A–Z.
- **Checked by** `DividesBoth` and `Longest` — The result repeats to form both inputs and has maximum length, or is empty when no divisor exists.
- **Model** — An arbitrary candidate must divide both lengths and match both periodic patterns.
- **Limit** — Comparison uses exact code units without case folding or normalization.
- **Mutation** — Stop the search before length one. The common block of `"AA"` and `"A"` disappears.

<!-- paired source -->

## Recognize a repeating block

A block must start both words and fit a whole number of times in each.
The solution tries lengths from the shorter word's length down to one.
It skips the character scans when either division leaves a remainder.

For a block of length `size`, check each character against the first
word's prefix or against the character one block earlier.

```csharp
if (text[i] != (i < size ? source[i] : text[i - size]))
    return false;
```

For `"ABABAC"` and `size = 2`, the check at index 5 compares `C` with
the `B` at index 3. The length divides evenly, but the word fails the scan.
To reach index 5, the loop must have passed the comparisons at indices
0 through 4. DotNetProve infers this property by following the branch
that continues the loop for an arbitrary earlier index. It checks the
empty prefix and the step that adds one character, including the safety
of the read on each side of the conditional expression.

The `DividesBoth` spec checks the actual returned string. For a nonempty
answer it checks the two remainders, both first blocks and every later
character. On its own this spec would accept a method that always returns `""`.

## Make the search compete with every valid length

`Longest` takes an arbitrary positive length `d`. Its assumptions say that
the prefix of that length repeats to form both words. Only the proof
knows which length we are comparing against. Both builds run the same
two-argument method.

```csharp
return new Solution().GcdOfStrings(a, b).Length >= d;
```

From that comparison, DotNetProve tries the invariant `size >= d`.
The search must establish it and preserve it on every path back to the test.

1. The shorter word has length at least `d`, so the initial size qualifies.
2. If `size > d`, subtracting one still leaves at least `d`.
3. If `size == d`, the remainders are zero and both scans succeed.
   The method returns before the next decrement.

A positive `d` therefore rules out reaching zero. Any earlier success
returns an even longer block. `DividesBoth` places no assumption on the
existence of a block, so it also checks words with no common divisor.
Together the two claims force exactly the longest valid block, or the
empty string when none exists.

See [early returns in string searches](../topics/loops.md#early-returns-in-string-searches)
for the loop shapes and a second example.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py GcdOfStrings
python3 examples/algorithms/check.py --fsharp GcdOfStrings
```

```text
64525 tests passed.
GcdOfStrings proved at 32, 64 bits — DividesBoth, Longest
```

The tests build repetitions explicitly for every pair of words over `A`
and `B` of lengths 1 through 7, plus nine selected cases. The proofs allow
all UTF-16 code units at lengths 1 through 1,000, including the problem's
uppercase English letters. They check termination, arithmetic and modeled
exceptions assuming sufficient memory.

For lengths `m` and `n` with `D` common positive divisors, the search takes
`O(min(m, n) + D × (m + n))` time and constant space apart from the result.

## Try a mistake

Skip candidates of length one. The only possible divisor of `"AA"` and
`"A"` is `"A"`, so the edited search misses it and returns the empty string.

For `GcdOfStrings("AA", "A")`, the runtime exercise requires `"A"` from the original and `""` from the edited copy in both languages.

```sh
python3 -B examples/algorithms/check-steps.py --only GcdOfStrings
```

### Another experiment

Return `str1.Substring(0, 1)` on success. For `"ABCABC"` and `"ABC"`,
the method now gives `"A"`, which cannot build either word. For `"AAAA"`
and `"AA"`, `"A"` works, but `"AA"` is longer. The second case explains why
the proof needs a separate optimality claim.

With this change, DotNetProve finds counterexamples to both claims at
both widths. It replays the search from entry to check that an actual
input reaches the wrong answer. The generated words can include
nonprinting characters because the spec allows all UTF-16 code units.

[How the prover learned to follow both returns](prover-gaps.md#choosing-between-strings)

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
