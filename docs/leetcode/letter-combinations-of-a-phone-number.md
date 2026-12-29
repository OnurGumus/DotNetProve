# 17. Letter Combinations of a Phone Number

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · [Problem](https://leetcode.com/problems/letter-combinations-of-a-phone-number/)

Digit 7 contributes four letters and digit 2 contributes three. The input `"72"` must yield 12 spellings starting with `"pa"`.

[C# solution](../../examples/algorithms/LetterCombinations/Solution.cs) · [C# proof](../../examples/algorithms/LetterCombinations/Proof.cs) · [F# solution](../../examples/algorithms/LetterCombinations/Solution.fs) · [F# proof](../../examples/algorithms/LetterCombinations/Proof.fs) · [Runtime tests](../../examples/algorithms/LetterCombinations/Program.cs)

- **Inputs** — 1–4 digits from 2 through 9, plus the empty string.
- **Checked by** `EverySpelling` — The proof checks the complete ordered public result on 4,681 inputs.
- **Model** — An independent literal keypad builds the Cartesian product, including 475,254 spellings across nonempty inputs.
- **Limit** — The finite domain ends at four digits. A larger alphabet or longer strings require a new check.
- **Mutation** — Apply the alphabet offset at 7 rather than after 7. The first letter for 7 shifts by one.

<!-- paired source -->

## How the proof works

`KeyWidth` checks each loop bound. `KeyMapping` checks the character at every legal choice against each key's first printed letter. At depth *i* the first *i* slots specify a prefix. Each child extends it by a distinct permitted letter, and later calls write only later slots. Consequently every valid spelling follows one unique path. The leaf constructs a string that copies all slots before any subsequent writes. Empty input skips the traversal.

`EverySpelling` uses [finite model checking](../topics/recursion.md#check-a-small-finite-domain). It calls the compiled solution for each input, checks the product of the key widths and reads each row number as a mixed-radix number. Each remainder selects one letter from an independent keypad, starting at the last position. This checks ordering, completeness and uniqueness without duplicating the recursive traversal.

The shared runtime harness builds the Cartesian product from an independent literal keypad and compares the entire ordered output for each input. Recursively appending every digit from 2 through 9 covers all lengths through four, including the empty input. It requires 4,681 inputs and 475,254 spellings, the sum of 26 to powers one through four. Both implementations run against this oracle.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `KeyMapping`, `EverySpelling` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py LetterCombinations
python3 examples/algorithms/check.py --fsharp LetterCombinations
python3 -B examples/algorithms/check-steps.py --only LetterCombinations
```

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
