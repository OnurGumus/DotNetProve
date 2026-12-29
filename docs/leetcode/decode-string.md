# 394. Decode String

**Proved at 32 and 64 bits** · [Level 5 · Induction and strategy](learning-path.md#level-5) · [Problem](https://leetcode.com/problems/decode-string/)

Read `2[a3[b]]` from the inside out. The inner block becomes `bbb`, the outer body becomes `abbb`, and the final text is `abbbabbb`.

[C# solution](../../examples/algorithms/DecodeString/Solution.cs) · [C# proof](../../examples/algorithms/DecodeString/Proof.cs) · [F# solution](../../examples/algorithms/DecodeString/Solution.fs) · [F# proof](../../examples/algorithms/DecodeString/Proof.fs) · [Runtime tests](../../examples/algorithms/DecodeString/Program.cs)

- **Inputs** — Valid encodings of 1–30 characters with counts 1–300 and output up to 100,000 characters.
- **Checked by** `EveryEncoding` — The proof checks the public scan and its transition for every legal character and frame.
- **Model** — A saved frame holds a parent and count. Closing it appends that many copies of the child.
- **Limit** — The input grammar guarantees balanced brackets, positive counts and complete decimal prefixes. Malformed input is outside the claim.
- **Mutation** — Leave the write offset unchanged after one block. A second copy then overwrites the first.

<!-- paired source -->

## Trace the stack

| After reading | Saved parent and count | Current text |
| --- | --- | --- |
| `2[` | empty, 2 | empty |
| `a3[` | empty, 2 then a, 3 | empty |
| `b]` | empty, 2 | abbb |
| `]` | empty stack | abbbabbb |

A close restores the last saved parent, appends the repeated child and clears
the pending count. `EveryEncoding` checks this rule for an arbitrary frame.

In `2[x3[ab]]`, the inner close produces `xababab` before the outer
close doubles it. Each unmatched opening bracket corresponds to a
stack entry containing the parent text and the pending repeat count.

Two checks call the public decoder directly.

- `DecimalBlock` writes each integer from 1 to 300 as decimal digits,
  attaches `[ab]` and compares the result with that many copies of `ab`.
  `DecimalPlace` checks the digit update separately.
- `NestedBlocks` checks `2[x3[y]]2[z]` for arbitrary lowercase letters
  `x` and `y`. The expected result is two copies of `xyyy` followed by
  `zz`. The nested block tests restoration of the saved parent. The
  adjacent block tests reuse of the stack after it becomes empty.

## How large can a write be?

`ExpandFrame` checks the complete closing operation on arbitrary parent
and child strings with a repeat count from 1 to 300 and combined output
length at most 100,000. It compares the string made from the buffer
with the parent followed by [repeated text](../reference/text-and-numbers.md#repeating-text).
`FrameCapacity` checks the length calculation and `AppendBlock` checks
one copy, including preservation of every position outside the write.

## Why the rule works at any nesting depth

 `Prove.FrameStep` reads the compiled public
method named in `EveryEncoding`. It checks the empty initial state, the
index and loop test, and the returned text. For each character it checks
that only an opening bracket saves the current pair and only a closing
bracket retrieves one. A balanced prefix has a saved pair at every close.
The stack depth cannot exceed the input length.

The verifier then executes the transition that the loop actually calls.
The spec compares both fields of the result with the rule for a literal,
a decimal digit, an opening bracket or a closing bracket. The active
frame starts empty at each opening. A close uses the complete child
and clears the pending count. Positive counts keep every intermediate
text within the final size bound. At the end of a valid input the stack
is empty and the active text is the decoded output.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `AppendBlock`, `ExpandFrame`, `NestedBlocks`, `EveryEncoding` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py DecodeString
python3 examples/algorithms/check.py --fsharp DecodeString
python3 -B examples/algorithms/check-steps.py --only DecodeString
```

[Learning path](learning-path.md#level-5) · [Study plan](study-plan.md)
