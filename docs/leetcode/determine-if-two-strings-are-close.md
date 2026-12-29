# 1657. Determine if Two Strings Are Close

**Proved at 32 and 64 bits** · [Level 3 · Optimality and choices](learning-path.md#level-3) · Hash map / set · [Problem](https://leetcode.com/problems/determine-if-two-strings-are-close/)

The words `"aab"` and `"abb"` are close. Swap the names of `a` and
`b` to get `"bba"`, then swap the first and last positions. The same
frequency pattern occurs in `"ccd"`, but neither operation can introduce
a letter that was absent.

[C# solution](../../examples/algorithms/CloseStrings/Solution.cs) · [C# proof](../../examples/algorithms/CloseStrings/Proof.cs) · [F# solution](../../examples/algorithms/CloseStrings/Solution.fs) · [F# proof](../../examples/algorithms/CloseStrings/Proof.fs) · [Runtime tests](../../examples/algorithms/CloseStrings/Program.cs)

- **Inputs** — Two words of 1–100,000 lowercase English letters each.
- **Checked by** `SameLettersAndFrequencies` — The decision matches equality of the letter sets and of the multisets of positive frequencies.
- **Model** — Position swaps reorder letters and global swaps permute frequencies among present letters.
- **Limit** — The walkthrough explains why the criterion characterizes reachability. The check produces no swap sequence.
- **Mutation** — Reject equal lengths at the first guard. Even two identical words fail.

<!-- paired source -->

## Why these two checks settle the question

A position swap preserves every count. A global swap exchanges the counts
of two **present** letters. So the set of letters must agree, and so must
the number of letters occurring once, twice, three times and so on.

Conversely, group the present letters of each word by frequency. Matching
group sizes let us pair the letters one to one within each group. Those
pairs define a permutation of the common alphabet. Break each cycle into
swaps of two letters. Every swap is legal because every letter in that
cycle remains present. The resulting word has the target count for each
letter. Fix each position in turn by swapping in the required letter from
the remaining suffix. Equal counts guarantee that such a position exists.

## Turn the argument into code

For inputs of 1 through 100,000 lowercase English letters, reject different
lengths first. Fill two 26-entry tables and compare their zero slots.

```csharp
for (int i = 0; i < a.Length; i++)
    if ((a[i] == 0) != (b[i] == 0)) return false;
```

For each frequency from zero through the common length, count how many of
the 26 slots have that value. A mismatch rules out the transformation.
For instance, `"aaaabb"` and `"aaabbb"` have the same letters, but only
the first word has a letter occurring twice. Scanning 26 slots per frequency
takes linear time for this fixed alphabet and constant extra release space.

## Check both answers

In `Proof.cs`, ask two different counting questions. First, how often
does each letter appear? Pick one letter and count it across the entire
word. This gives us a way to check the solution's single-pass updates.

```csharp
static int[] LetterCounts(string input)
{
    var counts = new int[26];
    for (int i = 0; i < counts.Length; i++)
        counts[i] = input.AsSpan().Count((char)('a' + i));
    return counts;
}
```

Second, how many letters have a given count? Use the same .NET
`Count` operation on the integer tables.

```csharp
var a = LetterCounts(word1);
var b = LetterCounts(word2);
bool sameLetters = Contract.ForAll(0, 26, i => (a[i] == 0) == (b[i] == 0));
bool sameGroups = Contract.ForAll(0, word1.Length + 1,
    f => a.AsSpan().Count(f) == b.AsSpan().Count(f));
```

For `"aab"`, the first two slots of `a` hold 2 and 1. So
`a.AsSpan().Count(2)` is 1. The other 24 slots are zero. Checking
frequency zero is harmless because `sameLetters` already compares which
slots are empty.

The prover [infers the counting rules](../topics/loops.md#frequency-tables)
for the reference table and both solution helpers. In `Profile`, the
next character changes exactly one slot. In `Multiplicity`, the total
grows by one exactly when the current slot equals `f`. In the comparison loops every earlier entry agrees. A
mismatch supplies a counterexample to the corresponding `ForAll`.

Finally the proof compares the returned Boolean with the conjunction of
equal lengths, `sameLetters` and `sameGroups`. This checks both acceptance
and rejection. Both builds use the same solution methods.

## Reproduce the result

[Set up DotNetProve](index.md#run-a-proof) and run both languages together.

```sh
dotnet prove example CloseStrings
```

```text
66434 tests passed.
CloseStrings proved at 32, 64 bits — SameLettersAndFrequencies
```

DotNetProve checks the C# decision criterion, safety and arithmetic.
The permutation argument above connects the criterion to arbitrary
sequences of swaps. As an independent check, the runtime tests explore
both operations directly for all pairs of equal-length words over
`a`, `b`, `c` of lengths one through five, plus five boundary and example cases.

## Try a mistake

Reverse the length comparison but keep the early return of `false`.
Even two copies of `"a"` now fail before the frequency comparison.

For `CloseStrings("a", "a")`, the runtime exercise requires `true` from the original and `false` from the edited copy in both languages.

```sh
dotnet prove example CloseStrings --mistake
```

### Another experiment

Change the different-length branch to return true. That accepts `"a"` and
`"aa"`, even though neither operation can change the length. The proof finds
unequal words at both widths. To try a custom edit, [build the edited project](../../examples/algorithms/README.md) in a checkout. The example command always uses its bundled sources.

[Learning path](learning-path.md#level-3) · [Study plan](study-plan.md)
