# Why Evaluate Division rounds once

[Return to Evaluate Division](evaluate-division.md) · [C# implementation](../../examples/algorithms/EvaluateDivision/Solution.cs) · [F# implementation](../../examples/algorithms/EvaluateDivision/Solution.fs)

If `a/b` and `a/c` both equal the smallest positive double, then
`b/c` is exactly 1. Computing the reciprocal of `a/b` as a double first
would overflow. Keeping a numerator and a denominator lets those two
small weights cancel before conversion.

## Represent the input exactly

Interpret each positive binary64 input as its exact stored value. For value *v* at most 20, shifting by 52 minus its base-two exponent gives an exact integer in [2⁵², 2⁵³). Use that integer over the corresponding power of two. The shift is between 48 and 1,126, including subnormals. Products use `BigInteger`, so no reciprocal or intermediate product rounds. A simple path uses at most 20 edges. Both integer bit lengths are at most 22,521, inside the exponent bounds of `BinaryRounding`.

## Choose the final precision

The checker keeps the exact powers of two on the compiled arithmetic operands. It checks every possible input exponent and every possible bit-length difference, both alignment outcomes, all three comparisons with halfway and both quotient parities.

The difference of the bit lengths gives the floor exponent of the quotient or one more. Comparing the integers after aligning them corrects that one-bit ambiguity. `BinaryRounding` checks the spacing exponent and tie rule. Divide in units of that spacing, with 2⁻¹⁰⁷⁴ the smallest unit. Twice the remainder compared with the divisor distinguishes below, at and above half a unit. At equality choose the even integer. The rounded significand is at most 2⁵³, so its conversion to double is exact. Scaling by the unit produces the nearest binary64 result, including zero or positive infinity at the range limits. This argument relies on the .NET integer and floating-point operations. An inconsistent cycle lies outside the proof domain and can make the answer depend on the first path found. The tests include equal tiny ratios whose reciprocals would overflow before cancellation.

## Break the conversion

The separate [traversal tests](../../examples/algorithms/README.md) change three parts of the public calculation
while leaving the rounding helper alone. Dropping a significand bit changes
the next representable value above 1. Misaligning the numerator changes 1/3.
Increasing the final exponent doubles 1. Each test runs the faulty method
in both languages and checks that `AllRatios` rejects the changed arithmetic
at both widths. The runtime result supplies the counterexample. The verifier
reports an unsupported calculation.
