# 238. Product of Array Except Self

**Proved at 32 and 64 bits** · [Level 2 · Every position](learning-path.md#level-2) · Array and string · [Problem](https://leetcode.com/problems/product-of-array-except-self/)

For `[2, 0, -3]` the middle answer is `-6`. Multiplying everything first
loses that information. Instead, ask which factors belong to the left
of a position and which belong to the right.

[C# solution](../../examples/algorithms/ProductExceptSelf/Solution.cs) · [C# proof](../../examples/algorithms/ProductExceptSelf/Proof.cs) · [F# solution](../../examples/algorithms/ProductExceptSelf/Solution.fs) · [F# proof](../../examples/algorithms/ProductExceptSelf/Proof.fs) · [Runtime tests](../../examples/algorithms/ProductExceptSelf/Program.cs)

- **Inputs** — 2–100,000 signed integers. The modular claim also covers factors outside −30…30.
- **Checked by** `EveryProduct` and `ExactWhenRepresentable` — Each slot holds the product of all other entries modulo 2³². A separate check proves exact multiplication when representable.
- **Model** — The proof compares independent prefix and suffix scans using unchecked 32-bit arithmetic.
- **Limit** — Exact integer results rely on the problem’s fit guarantees. The array check alone allows wraparound.
- **Mutation** — Add each value to the running product. After reading 2 the prefix becomes 3.

<!-- paired source -->

## Save the product before taking the next factor

| Index | Input | Product to its left | Product to its right | Answer |
| --- | --- | --- | --- | --- |
| 0 | 2 | 1 | 0 | 0 |
| 1 | 0 | 2 | −3 | −6 |
| 2 | −3 | 0 | 1 | 0 |

An empty product is one. The forward pass saves the running product
before multiplying by the current element.

```csharp
answer[i] = prefix;
prefix = unchecked(prefix * nums[i]);
```

The backward pass multiplies that saved value by the product of the
elements strictly after it. Only then does the current element enter
the running suffix.

```csharp
end--;
answer[end] = unchecked(answer[end] * suffix);
suffix = unchecked(suffix * nums[end]);
```

Both passes take linear time. The solution uses constant extra
space apart from the output array and performs no division.

## What does the proof observe?

Pick any valid index `k`. Compute two products directly from the input.
`Prefix` stops just before `k`. `Suffix` counts down to `k + 1`, inclusive.
The gap between them is exactly the factor to leave out.

```csharp
Prove.ReadOnly(nums);

int left = Prefix(nums, k);
int right = Suffix(nums, k + 1);
int[] answer = new Solution().ProductExceptSelf(nums);
return answer.Length == nums.Length && answer[k] == unchecked(left * right);
```

The empty write range protects the input. Only the proof knows `k`, so
the solution has to get every position right. At the first position
`Prefix` returns one without reading any elements. At the last position
`Suffix` does the same.

DotNetProve [infers the loop invariants](../topics/loops.md#running-products)
for both helpers and both passes. After the forward pass visits `k`,
`answer[k]` must hold `left`. The backward pass has to preserve that
value until it reaches `k`, then preserve the finished product for the
rest of the scan.

## Why is the arithmetic exact?

C# `unchecked` multiplication keeps the low 32 bits. The first proof
covers that behavior even on inputs outside the problem's value bounds.
The second proof, `ExactWhenRepresentable`, connects a multiplication
to its exact signed result.

```csharp
long exact = Math.BigMul(x, y);
Prove.Assume(int.MinValue <= exact && exact <= int.MaxValue);
return unchecked(x * y) == exact;
```

The [problem](https://leetcode.com/problems/product-of-array-except-self/)
allows 2 through 100,000 entries from −30 through 30 and guarantees that
each prefix product, suffix product and output fits a signed 32-bit integer.
Starting from one, apply the second proof at each step of the two scans.
The prefix and suffix promises make those values exact. The output promise
then makes their final multiplication exact too.

This last argument combines the two machine-checked claims using the
problem's guarantees. `[NoOverflow]` applies to the bounded multiplication
lemma. On unrestricted inputs, `EveryProduct` specifies the wrapped result.

## Reproduce the result

Use the [repository setup](index.md#run-a-proof).

```sh
python3 examples/algorithms/check.py ProductExceptSelf
python3 examples/algorithms/check.py --fsharp ProductExceptSelf
```

```text
97656 tests passed.
ProductExceptSelf proved at 32, 64 bits — EveryProduct, ExactWhenRepresentable
```

The tests omit each index in turn for every array of lengths 2 through 7
over −2 through 2, plus six examples and boundary cases. One length-100,000
array has a zero at each end and only thirties between them. Its interior
product is enormous. Every required product still fits. Requiring all
contiguous products to fit would wrongly exclude this input.

## Try a mistake

Change the prefix update from multiplication to addition. On `[2, 3]`,
the prefix before the second position becomes `1 + 2` instead of `1 × 2`.
The exercise checks just that output position.

For `ProductExceptSelf([2, 3])[1]`, the runtime exercise requires `2` from the original and `3` from the edited copy in both languages.

```sh
python3 -B examples/algorithms/check-steps.py --only ProductExceptSelf
```

### Another experiment

Store `prefix * nums[i]` in the first pass. On `[2, 3]` the output becomes
`[6, 6]` instead of `[3, 2]`. The prover retries the failed
invariant from entry on a short array and reports that `EveryProduct`
returns false. The multiplication lemma still passes, which isolates
the error to the choice of factors.

[Why the solver can postpone multiplication](prover-gaps.md#products-inside-loops)

[Learning path](learning-path.md#level-2) · [Study plan](study-plan.md)
