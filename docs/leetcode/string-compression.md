# 443. String Compression

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · Array and string · [Problem](https://leetcode.com/problems/string-compression/)

Compressing `"aabbbbbbbbbbbbc"` produces `"a2b12c"` in the first six
slots. The input and output share storage. How do we know that writing
the digits of one count cannot corrupt the next run?

[C# solution](../../examples/algorithms/StringCompression/Solution.cs) · [C# proof](../../examples/algorithms/StringCompression/Proof.cs) · [F# solution](../../examples/algorithms/StringCompression/Solution.fs) · [F# proof](../../examples/algorithms/StringCompression/Proof.fs) · [Runtime tests](../../examples/algorithms/StringCompression/Program.cs)

- **Inputs** — 1–2,000 characters, including digits and symbols. The proof accepts any character array in this range.
- **Checked by** `EveryRun` — The returned length and every used character encode the original maximal runs in place.
- **Model** — An arbitrary run and output position select the symbol or a digit of its decimal count.
- **Limit** — Slots beyond the returned length have no specified contents.
- **Mutation** — Write the count only for runs longer than two. The run `aa` loses its digit.

<!-- paired source -->

## Leave the unread suffix alone

`start` marks the beginning of the current run. `read` is the position
we are inspecting and `write` is the first unused output slot.

DotNetProve infers and checks two facts at each loop entry.

- The cursors satisfy `0 <= write <= start <= read <= chars.Length`.
- Every slot from `read` onward still contains its original character.

If the next character matches the current one, the loop continues without
writing. Only the last character of a run triggers writes. For example,
after the first two characters of `"aaaab"`, both `write` and `start`
are still zero. Reading the fourth `a` finishes the run, so the solution
writes `a4` into slots 0 and 1. The `b` at slot 4 is still available.

| Run length | Output width | Example |
| --- | --- | --- |
| 1 | 1 | `x` |
| 2 through 9 | 2 | `x2` |
| 10 through 99 | 3 | `x12` |
| 100 through 999 | 4 | `x100` |
| 1,000 through 2,000 | 5 | `x2000` |

Every width is at most the number of characters just consumed. That is
why the writer can catch up to the reader but can never overwrite the
next unread character.

## Check digits from the opposite direction

The implementation emits the symbol, then thousands, hundreds, tens
and units as needed. It uses the length limit of 2,000 to cover every
possible count in at most four digit writes. A singleton gets no digit.

The spec picks an arbitrary maximal run `[a, b)`. It requires both
outside neighbors, when present, to differ from the run's symbol.
It picks any position within the encoding and computes its decimal
place from the **right**. For a run of 12 copies of `b`, position 1
is the tens place and position 2 is the units place.

## Check where one run meets the next

Before changing the input, the proof computes the expected character,
the two boundaries of its run in the output, and the total output length.
`Size` adds the width of each completed run without writing any digits.

```csharp
char expected = Expected(chars, a, b, position);
int offset = Size(chars, a);
int next = Size(chars, b);
int length = Size(chars, chars.Length);

int used = new Solution().Compress(chars);
return used == length && used <= chars.Length && 0 <= offset &&
    next == offset + Width(b - a) && next <= used &&
    chars[offset + position] == expected;
```

The [inferred relationship](../topics/loops.md#in-place-run-encoding)
is that the writer and the counting loop agree on the length of the
completed runs. While a run is unfinished that length stays fixed.
`EveryRun` verifies three facts.

- The first output starts at zero and the last boundary equals the returned length.
- Each run advances the output by exactly its encoded width.
- Every position in that interval holds the expected symbol or digit.

Adjacent runs share a boundary. These facts exclude gaps and overlaps
without having to parse the output, which can itself contain digit symbols.
Whatever remains after the returned prefix is unrestricted.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py StringCompression
python3 examples/algorithms/check.py --fsharp StringCompression
```

```text
90576 tests passed.
StringCompression proved at 32, 64 bits — EveryRun
```

The runtime tests compare the prefix with a separate string built using
.NET's decimal formatter. They include all strings over `a1!` through
length 10, every single-run length through 2,000 and four mixed cases.
The proof allows all UTF-16 code units in arrays of lengths 1 through
2,000. It checks arithmetic, bounds, modeled exceptions and termination.

The same solution runs in both builds. It takes linear time and constant
extra space. The reference scans live entirely in `Proof.cs`.

## Try a mistake

Change the units test from `count > 1` to `count > 2`. Compressing `"aa"`
now gives just `"a"`. The counting loop still expects two slots.
DotNetProve checks a short input from entry and reports a false return.

For `Compress(['a', 'a'])`, the runtime exercise requires `2` from the original and `1` from the edited copy in both languages.

```sh
python3 -B examples/algorithms/check-steps.py --only StringCompression
```

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
