# 17. Letter Combinations of a Phone Number

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · [Problem](https://leetcode.com/problems/letter-combinations-of-a-phone-number/)

Digit 7 contributes four letters and digit 2 contributes three. The input `"72"` must yield 12 spellings starting with `"pa"`.

<!-- paired source -->

[C# solution](../../examples/algorithms/LetterCombinations/Solution.cs) · [C# proof](../../examples/algorithms/LetterCombinations/Proof.cs) · [F# solution](../../examples/algorithms/LetterCombinations/Solution.fs) · [F# proof](../../examples/algorithms/LetterCombinations/Proof.fs) · [Runtime tests](../../examples/algorithms/LetterCombinations/Program.cs)

## What the proof covers

- **Claim** (`EverySpelling`): The proof checks the complete ordered public result on 4,681 inputs.
- **Inputs**: 1–4 digits from 2 through 9, plus the empty string.
- **How it checks**: An independent literal keypad builds the Cartesian product, including 475,254 spellings across nonempty inputs.
- **Keep in mind**: The finite domain ends at four digits. A larger alphabet or longer strings require a new check.

## How the proof works

`KeyWidth` checks each loop bound. `KeyMapping` checks the character at every legal choice against each key's first printed letter. At depth *i* the first *i* slots specify a prefix. Each child extends it by a distinct permitted letter, and later calls write only later slots. Consequently every valid spelling follows one unique path. The leaf constructs a string that copies all slots before any subsequent writes. Empty input skips the traversal.

`EverySpelling` uses [finite model checking](../topics/recursion.md#check-a-small-finite-domain). It calls the compiled solution for each input, checks the product of the key widths and reads each row number as a mixed-radix number. Each remainder selects one letter from an independent keypad, starting at the last position. This checks ordering, completeness and uniqueness without duplicating the recursive traversal.

The shared runtime harness builds the Cartesian product from an independent literal keypad and compares the entire ordered output for each input. Recursively appending every digit from 2 through 9 covers all lengths through four, including the empty input. It requires 4,681 inputs and 475,254 spellings, the sum of 26 to powers one through four. Both implementations run against this oracle.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example LetterCombinations
```

## Try a mistake

Apply the alphabet offset at 7 rather than after 7. The first letter for 7 shifts by one.

The edit must refute `KeyMapping`, `EverySpelling` in both languages at 32 and 64 bits.

```sh
dotnet prove example LetterCombinations --mistake
```

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
