# 151. Reverse Words in a String

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · Array and string · [Problem](https://leetcode.com/problems/reverse-words-in-a-string/)

For `"  red   fox 7 "` we want `"7 fox red"`. How can we specify where
the `o` in `fox` belongs without writing a second word-reversal algorithm?

[C# solution](../../examples/algorithms/ReverseWords/Solution.cs) · [C# proof](../../examples/algorithms/ReverseWords/Proof.cs) · [F# solution](../../examples/algorithms/ReverseWords/Solution.fs) · [F# proof](../../examples/algorithms/ReverseWords/Proof.fs) · [Runtime tests](../../examples/algorithms/ReverseWords/Program.cs)

- **Inputs** — 1–10,000 characters including at least one non-space. Word characters can extend beyond letters and digits.
- **Checked by** `WordPositions` — The result reverses the words, preserves letters within each word and uses one space between words.
- **Model** — The proof follows an arbitrary non-space character and counts the words and letters in its suffix.
- **Limit** — Only the ordinary space separates words. All-space inputs have no witness.
- **Mutation** — Keep the final buffer separator. Even a single word gains a trailing space.

<!-- paired source -->

## Scan left, copy forward

Read the input from right to left. Each time we see a space, we move
`end` to that position. When we reach the first character of a word,
we know its entire range `[i, end)`. Copy it into the buffer in its
original order and append one space.

```csharp
int length = end - i;
s.AsSpan(i, length).CopyTo(buffer.AsSpan(written));
written += length;
buffer[written++] = ' ';
```

The source span covers just the word. The destination span starts at
the next free slot and extends to the end of the buffer. `CopyTo` writes
exactly `length` characters. The [span check](prover-gaps.md#span-temporaries-in-loops)
lets us prove this call directly inside the loop.

The buffer has room for one extra space. Even if the input already has
perfect spacing, the temporary separator after the last word fits.
`new string(buffer, 0, written - 1)` drops that separator. Every input
character is visited once by the scan and copied at most once. Both time
and extra space are linear in the input length.

## Count output slots instead of rebuilding the answer

The proof assigns a cost to each input character. A space costs zero,
the first character of a word costs two, and every other character costs
one. The extra slot at each word start pays for that word's separator.

| Input word | Cost including its separator | Cost of words to its right | Output start |
| --- | --- | --- | --- |
| `red` | 4 | 6 | 6 |
| `fox` | 4 | 2 | 2 |
| `7` | 2 | 0 | 0 |

The total cost is 10, so the answer has 9 characters. The `o` is one
position into `fox`. It goes at output position `2 + 1 = 3`.

The proof uses an ordinary C# helper to compute this number. The prover
checks the helper's loop too.

```csharp
static int Size(string s, int from)
{
    int size = 0;
    for (int i = from; i < s.Length; i++)
    {
        if (s[i] == ' ') continue;
        size++;
        if (i == 0 || s[i - 1] == ' ') size++;
    }
    return size;
}
```

## Check every word and separator

Choose any non-space character. The nearest spaces tell us which word
owns it. `LastIndexOf` returns −1 when there is no earlier space, so
adding one gives zero for a word at the beginning. When `IndexOf` finds
no later space, the word ends at the length of the string.

```csharp
Prove.Assume(1 <= s.Length && s.Length <= 10000);
Prove.Assume(0 <= position && position < s.Length && s[position] != ' ');

int start = s.LastIndexOf(' ', position) + 1;
int next = s.IndexOf(' ', position);
int end = next < 0 ? s.Length : next;
string result = new Solution().ReverseWords(s);

int offset = Size(s, end);
return result.Length == Size(s, 0) - 1 &&
    result[offset + (position - start)] == s[position] &&
    (offset == 0 || result[offset - 1] == ' ');
```

`Size(s, end)` counts exactly the words to the right, including a
separator for each one. Keeping the same character offset within the
chosen word preserves its spelling. The last condition checks the space
before every word except the first. Subtracting one from `Size(s, 0)`
accounts for the final separator that the constructor drops.

The solver can choose any non-space position, so this one proof checks
all the words. An input made entirely of spaces admits no such choice.
That matches the requirement that the input have at least one word.

## What the loop proves

The forward loop in `Size` splits the count into two parts. At every
boundary, the amount counted so far plus the cost still to come equals
the cost of the original suffix. The prover checks how both increments
maintain this equality, including the extra slot at the start of a word.

In the solution's backward loop, the suffix starting at `i` consists of complete
words in the buffer and a pending word fragment of length `end - i`.
The [inferred invariant](../topics/loops.md#copying-words-in-reverse-order)
equates the suffix cost with `written + (end - i)`.

For example, suppose we have already written `"7 "` and just scanned
the `x` and `o` in `fox`. The cost so far is four, two written and two
pending. Reading `f` contributes two more slots because it starts a word.
Copying `"fox "` brings the written length to six and clears the pending
fragment. Later copies start after those six characters.

The prover checks the actual span copy, including the conversion from
character indices to byte offsets. The solution needs only the original
input string. The proof stores no table of suffix sizes.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py ReverseWords
python3 examples/algorithms/check.py --fsharp ReverseWords
```

```text
88569 tests passed.
ReverseWords proved at 32, 64 bits — WordPositions
```

The tests compare against split, reverse and join for every input with
a word over the alphabet `a`, `1` and space through length 10, plus seven
examples and boundary cases. The proof covers lengths 1 through 10,000
with at least one word. It treats only the ordinary space as a separator,
allowing every other UTF-16 code unit in a word. This covers all allowed
letters and digits. It checks termination, arithmetic and modeled exceptions
assuming sufficient memory.

## Try a mistake

Use `written` as the constructor's length. The method now returns
`"A hi "` for `" hi  A "`. Every letter remains in the correct position.
Only the length check catches the unwanted space at the end.

[How the prover copies a selected range](prover-gaps.md#copying-text-in-both-directions)

For `ReverseWords("a b")`, the runtime exercise requires `"b a"` from the original and `"b a "` from the edited copy in both languages.

```sh
python3 -B examples/algorithms/check-steps.py --only ReverseWords
```

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
