# 1456. Maximum Number of Vowels in a Substring of Given Length

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · Sliding window · [Problem](https://leetcode.com/problems/maximum-number-of-vowels-in-a-substring-of-given-length/)

With `s = "abciiidef"` and `k = 3`, the window `"iii"` scores three.
The three copies of the same letter each contribute one. How can the
proof track every occurrence without enumerating substrings?

[C# solution](../../examples/algorithms/MaxVowels/Solution.cs) · [C# proof](../../examples/algorithms/MaxVowels/Proof.cs) · [F# solution](../../examples/algorithms/MaxVowels/Solution.fs) · [F# proof](../../examples/algorithms/MaxVowels/Proof.fs) · [Runtime tests](../../examples/algorithms/MaxVowels/Program.cs)

- **Inputs** — 1–100,000 characters and a width from one through the length. The alphabet is unrestricted.
- **Checked by** `MostVowels` — The answer equals the largest vowel count in any full window.
- **Model** — The reference counts occurrences of characters in `aeiou`, including repeats.
- **Limit** — Uppercase vowels do not count under this definition.
- **Mutation** — Delay removing the outgoing vowel. On `"aa"` a window of width 1 can score 2.

<!-- paired source -->

## Charge one point per vowel

Give each of `a`, `e`, `i`, `o` and `u` weight one and every other
character weight zero. The scan checks both boundaries as they move.

```csharp
if (IsVowel(s[i])) count++;
if (i >= k && IsVowel(s[i - k])) count--;
```

| Window | Arriving | Departing | Vowels |
| --- | --- | --- | --- |
| abc | c | — | 1 |
| bci | i | a | 1 |
| cii | i | b | 2 |
| iii | i | c | 3 |
| iid | d | i | 2 |

## Check the update and the maximum separately

The spec names the five vowels independently of `IsVowel` and asks for
the exact maximum. A repeated letter in a window contributes once per
position, so `"iii"` scores three.

```csharp
[Prove, NoThrow, NoOverflow]
static bool MostVowels(string s, int k)
{
    Prove.Assume(1 <= k && k <= s.Length && s.Length <= 100000);
    var windows = Prove.Windows(s, k);
    var counts = Prove.Count(windows, "aeiou");
    int expected = Prove.Max(counts);
    return new Solution().MaxVowels(s, k) == expected;
}
```

Read the spec in three steps. `Windows` selects the complete substrings.
`Count` scores each substring by matching positions. `Max` takes the
largest of those counts. For `"abciii"` and width 3, the counts are
`[1, 1, 2, 3]`. Changing the last step to `Min` would ask for 1.

The [text window rule](../topics/loops.md#counting-characters-in-a-window)
checks two facts after any number of characters have been processed.

1. **Current count.** Before the first full window, `count` covers the
   whole prefix. After that it covers exactly the last `k` characters.
   Sliding from `"abc"` to `"bci"` adds one for `i` and removes one for
   `a`. The count stays at one.
2. **Best count.** The first full window sets a score that a real window
   attains, even if that score is zero. Each later step adds exactly one
   new candidate. If its score is higher, it wins. Otherwise the previous
   maximum is still attainable and no completed window beats it.

The prover checks these facts at the start and after executing one
arbitrary iteration. At exit, every full window has competed. The same
two-parameter solution runs in both builds and uses linear time and
constant extra space.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py MaxVowels
python3 examples/algorithms/check.py --fsharp MaxVowels
```

```text
73842 tests passed.
MaxVowels proved at 32, 64 bits — MostVowels
```

The proof covers every legal width and lengths 1 through 100,000. It
allows all UTF-16 code units and counts only the five lowercase vowels.
The tests recount each substring directly over all strings through length
8 on the alphabet `a`, `b`, `e`. They also check every lowercase letter
alone and four example or boundary cases.

## Try a mistake

Change the departure test to `i > k`. With `"aa"` and width 1, the second
vowel arrives and the first never leaves. The count reaches 2 in a
one-character window. The prover can confirm the mistake by running the
changed code from the beginning on two characters. In one run both widths
found `"ie"` with `k = 1`. The particular vowels may vary.

The edit must refute `MostVowels` in both languages at 32 and 64 bits.

```sh
python3 -B examples/algorithms/check-steps.py --only MaxVowels
```

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
