# 392. Is Subsequence

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · Two pointers · [Problem](https://leetcode.com/problems/is-subsequence/)

Does `"aba"` occur in `"aabba"` if we allow gaps? We can use positions
`[0, 2, 4]` or `[1, 3, 4]`. A proof has to accept either witness and
explain why a failed search rules out *every* witness.

[C# solution](../../examples/algorithms/IsSubsequence/Solution.cs) · [C# proof](../../examples/algorithms/IsSubsequence/Proof.cs) · [F# solution](../../examples/algorithms/IsSubsequence/Solution.fs) · [F# proof](../../examples/algorithms/IsSubsequence/Proof.fs) · [Runtime tests](../../examples/algorithms/IsSubsequence/Program.cs)

- **Inputs** — A pattern of 0–100 and text of 0–10,000 characters. Both can contain arbitrary UTF-16 code units.
- **Checked by** `ExactlyWhenEmbedded` — The result is true exactly when the pattern occurs in order with gaps allowed.
- **Model** — A reference table records reachable prefix lengths. A text position can contribute only once.
- **Limit** — Matching uses exact character equality, including case.
- **Mutation** — Advance on a mismatch. Even `"a"` against `"a"` fails.

<!-- paired source -->

## Take the first available match

```csharp
int matched = 0;
for (int j = 0; j < t.Length; j++)
{
    if (matched == s.Length) break;
    if (s[matched] == t[j]) matched++;
}
return matched == s.Length;
```

Once we use a text position, the loop advances past it. That prevents
one character from satisfying two requirements. The empty pattern succeeds
without indexing either string. The method takes at most one pass over
the text and uses constant extra space. It has the same two arguments
in both builds.

## Give evidence for either answer

The greedy scan commits to the earliest match. To check that choice,
write a reference that keeps **both** possibilities for every character
in `t`. We can skip it and keep every prefix we already formed. Or we
can use it to extend a shorter prefix by one character.

```csharp
static bool CanMatch(string s, string t)
{
    var possible = new bool[s.Length + 1];
    possible[0] = true; // Deleting everything always produces the empty prefix.
    for (int j = 0; j < t.Length; j++)
        for (int i = s.Length; i > 0; i--)
            if (s[i - 1] == t[j] && possible[i - 1])
                possible[i] = true;
    return possible[s.Length];
}

[Prove, NoThrow, NoOverflow]
static bool ExactlyWhenEmbedded(string s, string t)
{
    Prove.Assume(s.Length <= 100 && t.Length <= 10000);
    bool expected = CanMatch(s, t);
    return new Solution().IsSubsequence(s, t) == expected;
}
```

After reading `j` characters, `possible[i]` says whether deleting some
of those characters can leave exactly the first `i` characters of `s`.
Only the empty prefix is possible at the start. The last slot answers
the original question, including when the pattern is empty.

**Why count down?** Try `s = "aa"` and `t = "a"`. The table starts at
`[true, false, false]`. We check length 2 first, while length 1 is
still false. Then length 1 becomes true, leaving `[true, true, false]`.
Counting up would let that same `a` set both entries.

This dynamic program uses one Boolean per prefix and checks every
pair of positions. Only the proof build contains it. The submitted
solution still uses constant extra space.

## Why the greedy scan cannot miss a match

Let `M(j)` be the maximum prefix length using only the first `j` text
positions. For `s = "aba"` and `t = "aabba"`, the scan follows this table.

| Text read | Longest prefix | Length | Reason |
| --- | --- | --- | --- |
| Empty | Empty | 0 | No positions are available. |
| `a` | `a` | 1 | The first requirement is met. |
| `aa` | `a` | 1 | The next character must be `b`. |
| `aab` | `ab` | 2 | The new `b` extends the match. |
| `aabb` | `ab` | 2 | The next character must be `a`. |
| `aabba` | `aba` | 3 | The final `a` completes the pattern. |

One new text position can add at most one character. To see why, remove
that position from any longer match. The remaining positions were
already available, so they can spell at most `M(j)` characters.
An improvement must therefore use the new position for `s[M(j)]`.
Conversely, if the new character matches that requirement, append it
to any previous match of maximum length.

Any reachable prefix can be shortened by dropping its last few matches.
So the table has a run of true entries through index `M(j)`, followed
by false entries. The [ordered matching rule](../topics/loops.md#ordered-matches)
checks this property for the table and `matched == M(j)` for the greedy
scan. It also checks that both loops make progress. The early exit is
safe because extra text cannot undo a complete match.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py IsSubsequence
python3 examples/algorithms/check.py --fsharp IsSubsequence
```

```text
64901 tests passed.
IsSubsequence proved at 32, 64 bits — ExactlyWhenEmbedded
```

The proof covers pattern lengths 0 through 100 and text lengths 0 through
10,000. It allows every UTF-16 code unit, including all lowercase English
letters. The tests enumerate all deletion outcomes of binary texts through
length 8 and compare them with every binary pattern through length 6.
Four more cases exercise longer inputs and other letters.

## Try a mistake

Advance the pattern cursor on a mismatch instead of a match. Even
`"a"` against `"a"` now fails because the cursor never moves.

The edit must refute `ExactlyWhenEmbedded` in both languages at 32 and 64 bits.

```sh
python3 -B examples/algorithms/check-steps.py --only IsSubsequence
```

### Another experiment

Return `matched > 0`. The method accepts `"aa"` in `"a"` and rejects the
empty pattern. Both widths find the empty-pattern counterexample. The
[regression tests](../../tests/csharp/PrefixMatches.cs) also check the
partial match explicitly.

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
