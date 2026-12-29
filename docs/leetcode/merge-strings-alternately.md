# 1768. Merge Strings Alternately

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · Array and string · [Problem](https://leetcode.com/problems/merge-strings-alternately/)

Merging `"xy"` with `"abcd"` should give `"xaybcd"`. How do we check the
transition from alternating letters to copying the longer word's suffix?

[C# solution](../../examples/algorithms/MergeAlternately/Solution.cs) · [C# proof](../../examples/algorithms/MergeAlternately/Proof.cs) · [F# solution](../../examples/algorithms/MergeAlternately/Solution.fs) · [F# proof](../../examples/algorithms/MergeAlternately/Proof.fs) · [Runtime tests](../../examples/algorithms/MergeAlternately/Program.cs)

- **Inputs** — Two strings of 1–100 characters each. Any UTF-16 code units work, beyond lowercase letters.
- **Checked by** `MergedString` — The returned string alternates from the first input and includes the longer suffix in order.
- **Model** — Each output index selects one original character. String construction copies the buffer.
- **Limit** — A surrogate pair can split across positions. The claim concerns code units.
- **Mutation** — Read even positions from the second string. The result starts with `a` instead of `x`.

<!-- paired source -->

## Work out the source of one character

```csharp
if (i < 2 * pairs)
    output[i] = i % 2 == 0 ? a[i / 2] : b[i / 2];
else
    output[i] = a.Length > b.Length ? a[i - pairs] : b[i - pairs];
```

`pairs` is the shorter length. The first two pairs supply `x, a, y, b`.
Position 4 is the first unpaired letter. Subtracting the two letters already
supplied by `"xy"` gives index 2 in `"abcd"`, which holds `c`.

## Infer the completed prefix

Pick any position `k` before the loop counter. Which branch would the code
have taken there? The prover follows those branches with `k` in place of
`i` and stops just before the assignment. That supplies a candidate rule
for the characters already written. The prover then executes the actual
iteration and checks that the rule still holds, now including position `i`.

The [inferred rule](../topics/loops.md#counted-loops) describes what this
loop writes. The `Buffer` spec checks whether those writes are correct.
Its independent `Expected` helper first asks whether either word has
run out, then uses the low bit of `k` to select a word. Checking the
length as well catches extra or missing characters.

Both words have length 1 through 100. The proof permits every UTF-16 code
unit, which includes the lowercase English letters in the problem.

## Check the returned string

```csharp
public string MergeAlternately(string word1, string word2) =>
    new string(Interleave(word1, word2));
```

`MergedString` checks the same length and character rule on the public method.
The string must preserve the characters the array held at construction time.
The prover saves that version of the array's contents. Later array writes
cannot change the string. [How this example improved DotNetProve](prover-gaps.md#string-construction).

## Reproduce the result

Use the [repository setup](index.md#run-a-proof). The runner builds the prover
from this checkout, including the character array constructor rule.

```sh
python3 examples/algorithms/check.py MergeAlternately
python3 examples/algorithms/check.py --fsharp MergeAlternately
```

```text
10003 tests passed.
MergeAlternately proved at 32, 64 bits — Buffer, MergedString
```

The runtime harness checks all 10,000 length pairs with seeded words plus
three examples. The proofs cover every character at every position for
the allowed lengths. They also check termination, arithmetic and modeled
exceptions, assuming sufficient memory for the allocations.

## Try a mistake

Take both letters of each pair from the second word. The first two pairs
become `aa` and `bb`. The final `cd` still comes from the longer word.

For `MergeAlternately("xy", "abcd")`, the runtime exercise requires `"xaybcd"` from the original and `"aabbcd"` from the edited copy in both languages.

```sh
python3 -B examples/algorithms/check-steps.py --only MergeAlternately
```

### Another experiment

What happens if you swap the arguments of `Interleave` in the public method?
For `"a"` and `"b"`, the result becomes `"ba"` instead of `"ab"`.
The helper still merges its arguments correctly, so `Buffer` passes.
Only `MergedString` sees the arguments in the wrong order. Keeping both
checks tells you where to look.

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
