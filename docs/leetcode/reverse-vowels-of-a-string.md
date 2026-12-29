# 345. Reverse Vowels of a String

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · Array and string · [Problem](https://leetcode.com/problems/reverse-vowels-of-a-string/)

In `"aB!EA"` the vowels are `a`, `E` and `A`. The result is `"AB!Ea"`.
How can a proof tell whether the two ends traded places, even when two
vowels happen to be the same letter?

[C# solution](../../examples/algorithms/ReverseVowels/Solution.cs) · [C# proof](../../examples/algorithms/ReverseVowels/Proof.cs) · [F# solution](../../examples/algorithms/ReverseVowels/Solution.fs) · [F# proof](../../examples/algorithms/ReverseVowels/Proof.fs) · [Runtime tests](../../examples/algorithms/ReverseVowels/Program.cs)

- **Inputs** — 1–300,000 characters. The proof allows more than printable ASCII.
- **Checked by** `ReversesOnlyVowels` — Every non-vowel stays fixed and vowel occurrences appear in reverse order, preserving case.
- **Model** — The reference counts vowels from opposite ends using the ten English vowel letters in both cases.
- **Limit** — Accented letters and other Unicode vowels remain fixed.
- **Mutation** — Write the right vowel back to its old position. In `"aB!EA"` both ends now contain `A`.

<!-- paired source -->

## Narrow the search from both ends

Start with `s.ToCharArray()`. Every position already has its original
character. Skip a non-vowel on either side. When both ends hold vowels,
copy each one to the opposite end.

```csharp
letters[left] = s[right];
letters[right] = s[left];
left++;
right--;
```

Both reads use the original string. Writing the first destination leaves
the second source intact. Each iteration shortens the remaining interval,
so the scan takes linear time. The writable copy takes linear space.
If one character remains in the middle, it already has the right value.

## Match occurrences from opposite ends

Choose an output position `i` and a possible source position `j`.
Both range over the entire string. Count vowels strictly before `i`
and strictly after `j` in the original input.

```csharp
const string Vowels = "AEIOUaeiou";
int before = s.AsSpan(0, i).CountAny(Vowels.AsSpan());
int after = s.AsSpan(j + 1).CountAny(Vowels.AsSpan());
```

For `"aB!EA"`, the three vowel positions pair up as follows.

| Output position i | Vowels before i | Source position j | Vowels after j | Required output |
| --- | --- | --- | --- | --- |
| 0 | 0 | 4 | 0 | A |
| 3 | 1 | 3 | 1 | E |
| 4 | 2 | 0 | 2 | a |

Why does this cover every vowel? If there are `m` vowels, counting from
either end assigns each number from zero through `m - 1` exactly once.
For each vowel position `i`, exactly one vowel position `j` has the
matching count. Repeating a letter leaves that argument intact.

```csharp
if (result.Length != s.Length) return false;
if (!Vowels.Contains(s[i])) return result[i] == s[i];
return !Vowels.Contains(s[j]) || before != after || result[i] == s[j];
```

The last line imposes a character check precisely when `j` is the matching
vowel. The separate non-vowel check also covers strings with no vowels.

## What the loop proves

The [loop checker](../topics/loops.md#reversing-selected-characters) checks
that the two ends have passed equally many vowels. Skipping a non-vowel
changes neither count. A swap advances both counts by one.

A matched pair therefore stays inside the remaining interval together
or leaves it together. Inside, the original characters are still present.
Outside, the output already has the required character. If only one
position remains, its partner can only be itself. This explains why the
loop can stop at `left == right`.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py ReverseVowels
python3 examples/algorithms/check.py --fsharp ReverseVowels
```

```text
97755 tests passed.
ReverseVowels proved at 32, 64 bits — ReversesOnlyVowels
```

The tests use a stack as an independent oracle. They cover every word
of lengths 1 through 7 over `aEo!.`, every printable ASCII character in
a mixed string, two examples and three length-300,000 cases. The proof
allows all UTF-16 code units at lengths 1 through 300,000. This includes
the entire printable ASCII domain. It checks the returned string,
termination, arithmetic and modeled exceptions assuming sufficient memory.

## Try a mistake

Change the second assignment to `letters[right] = s[right]`. The method
now returns `"EE"` for `"aE"`. For `i = 1` and `j = 0`, there is one
vowel before `i` and one after `j`. The proof requires `result[1] == 'a'`.
The checkout finds a two-character counterexample at each width.

[How the prover copies strings into arrays](prover-gaps.md#copying-text-in-both-directions)

The edit must refute `ReversesOnlyVowels` in both languages at 32 and 64 bits.

```sh
python3 -B examples/algorithms/check-steps.py --only ReverseVowels
```

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
