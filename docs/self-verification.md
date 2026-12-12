# Proving parts of DotNetProve

Run `tests/run.sh --self` with Z3 on PATH. The normal tool reads a separate Release
build with `SelfProof=true`, which enables contracts and loop annotations. The
[expected report](../tests/self.expected) covers six methods at both native widths.
A skipped proof fails this check. The [runtime checks](../tests/self/Program.cs)
compile the same production helpers without the annotations.

These are local guarantees under the stated preconditions. They depend on the IL
interpreter, its models and Z3. They do not establish that the whole prover is
sound or that all its callers satisfy the preconditions.

## Constant folding

[ConstantBits](../src/DotNetProve/ConstantBits.cs) specifies the low-bit mask, sign
extension, the guard against division or remainder by zero and signed overflow,
and arithmetic right shift including counts at least as large as the word.
The mask accepts any nonnegative width. The other helpers cover widths 1 through 64.

The runtime checks use `BigInteger` as a separate reference, including every pair
of words through eight bits and boundary values through 64 bits. In temporary
copies the prover caught a mask branch that missed width 64, a logical shift in
sign extension, missing division guards and a shift without the count clamp.

## Type names

[GenericArgsAt](../src/DotNetProve/TypeNames.cs) returns the first eligible `<`,
or −1 if none exists. An opening bracket at the beginning or immediately after
`/`, `.`, `<` or `,` can start a compiler-generated name. The loop invariant rules
out any earlier eligible bracket. Changing the first acceptable index from 1 to 2
broke that invariant on both widths.

`SplitArgs` calls `ArgumentEnd` at each top-level boundary. The scanner proves its
result is between the start and the string length, and points to a comma or the
end. Two counters in the proof build count opening and closing brackets separately.
The loop checks that depth is their difference and that it stops at a comma exactly
when the counts match. Changing the split depth from zero to one broke the assertions
on both widths. Unbalanced input can have negative depth, as in the original parser.

The list construction and returned array in `SplitArgs` remain outside the proof.
Runtime checks compare the parser with a linear search and the original split loop
on all 55,987 strings of length zero through six over `a/.,<>`. They also check
216 triples of known arguments, including nested generics, empty arguments,
compiler-generated names and Unicode.

## Findings from the trials

| Issue | Finding | Treatment in this trial |
| --- | --- | --- |
| [#49](https://github.com/OnurGumus/DotNetProve/issues/49) | An unrelated static initializer blocks a pure helper | Keep the production arithmetic in a separate class. |
| [#50](https://github.com/OnurGumus/DotNetProve/issues/50) | Character search lacked a model | Model the first match or absence in the requested suffix, with null and range checks. |
| [#51](https://github.com/OnurGumus/DotNetProve/issues/51) | The string receiver diagnostic hid the unsupported call | Include the member signature in the diagnostic. |
| [#52](https://github.com/OnurGumus/DotNetProve/issues/52) | A local `List<string>` builder is unsupported | Prove the scan separately and exercise the builder at runtime. |
| [#53](https://github.com/OnurGumus/DotNetProve/issues/53) | String arrays are unsupported | Check the returned strings at runtime. |
| [#54](https://github.com/OnurGumus/DotNetProve/issues/54) | A compiler-generated switch prevents loop analysis | Move the character pattern into a helper. |
| [#55](https://github.com/OnurGumus/DotNetProve/issues/55) | Read-only string getters were rejected in annotated loops | Accept framework length and index reads and retain their safety checks. |
| [#58](https://github.com/OnurGumus/DotNetProve/issues/58) | The CLI function shadowed the annotation type | Rename the CLI function to `ProveMethod`. |
| [#59](https://github.com/OnurGumus/DotNetProve/issues/59) | Four repeated index reads led to a solver timeout | Pass the character to the pattern helper once. |
| [#60](https://github.com/OnurGumus/DotNetProve/issues/60) | Character search inside a quantified predicate needs a separate result for each index | Refuse this case until the model can express that dependency. |
