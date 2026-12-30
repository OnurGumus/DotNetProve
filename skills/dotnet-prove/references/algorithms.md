# Loops and data structures

## Array inputs

- In C# or F#, use [inclusive integer array bounds](https://onurgumus.github.io/DotNetProve/topics/arrays.html#bound-an-integer-array)
  inside `Prove.Assume` when required by the problem. `Prove.LengthBetween(a, lo, hi)`
  bounds length and `Prove.AllBetween(a, lo, hi)` bounds values. Empty arrays pass
  the value test. Preserve the requested domain.
- With `CONTRACTS_FULL`, `Prove.ReadOnly(a)` declares the empty write range
  `Prove.Modifies(a, 0, 0)`. Other ranges still permit writes. Put it after
  method preconditions or after a loop invariant. This marker throws if
  executed. If an older tool reports `throws at Prove::ReadOnly`, treat
  the claim as unresolved. Use a matching tool or spell out the empty
  range with `Prove.Modifies` and recheck both widths.

## Finite domains, balanced scans and weighted paths

- For a [small complete domain](https://onurgumus.github.io/DotNetProve/topics/recursion.html#check-a-small-finite-domain),
  start an optimized parameterless Boolean spec with `Prove.EachInt(lo, hi)`
  or `Prove.EachString(alphabet, minLength, maxLength)`. Use literal inclusive
  bounds, one local per input, and an independent result comparison. Check
  the whole Cartesian product fits the 100,000 case limit. Never shrink a
  requested domain to fit. Only 32-bit and 64-bit targets are supported.
  A skipped or interrupted enumeration stays open.
- For a [balanced stack fold](https://onurgumus.github.io/DotNetProve/leetcode/decode-string.html),
  `Prove.FrameStep<T>` checks the named scan's empty seed, push and pop
  paths, loop and final projection. Compare both fields of the extracted
  transition on arbitrary active and saved states. Explain why valid
  prefixes meet the bounds, including the combined size at a close.
- For [weighted paths](https://onurgumus.github.io/DotNetProve/leetcode/evaluate-division.html),
  `Prove.ConsistentWeights` requires stable pairs, aligned positive weights
  and exact path consistency. Compare the public array with
  `Prove.RelativeWeights` using `Enumerable.SequenceEqual`. The rule checks
  repeated edge relaxation, exact products and one nearest-even conversion.
  A counted loop can convert each input weight to an exact fraction once
  before answering queries. The checker verifies the conversion and requires
  the same index for the input, stored fraction and edge lookup.
  It accepts up to 64 edges. Inconsistent cycles or a different rounding
  policy require a different spec.

## Constant-step counters

For optimized C# and F# loops, try a separate result spec first. Start
the signed 32-bit index at zero and increment it once while it is below
an integer bound. The prover can infer constant additions or subtractions
on scalar locals. For [nested counters](https://onurgumus.github.io/DotNetProve/topics/loops.html#counting-rows-of-a-caller-supplied-width),
each bound can be a literal or a signed 32-bit argument. A Boolean
argument can select between constant updates or guard an inner loop.
Keep the inputs arbitrary. Check both flag values, zero and negative
bounds, overflow and a wrong increment. Cast before multiplying when
the count needs 64 bits. Missing
inference or a loop still running at the exploration limit leaves the
claim open.

For an annotated `while (true)` with an early return, supply an explicit
`Prove.Decreases` and check the invariant on entry and on every path back
to the header. Forward switch cases are supported inside the body. Check
the default path and at least one case that breaks a property.

## F# algorithm proofs

Use `dotnet prove example --list` to find [bundled lessons](https://onurgumus.github.io/DotNetProve/leetcode/index.html#run-a-proof).
Run `dotnet prove example HouseRobber` to exercise C# and F# and check
every named proof at 32 and 64 bits. Add `--mistake` to reproduce the
deliberate edit. Distinguish a concrete runtime mismatch from a solver
refutation. The command builds bundled sources in a temporary directory.
For edits to a user's code, build and check their own assembly.
For another project, follow the [F# setup](fsharp.md) and use the prover
and annotations from the same version.

- **Counted loops.** Try an optimized `while i < values.Length do` with
  `i` starting at zero and `i <- i + 1` at the end. For a supported scan
  the prover can infer the prefix property. If you need a written invariant,
  try just the algorithm-specific fact first. The prover can infer the
  [range and decreasing measure](https://onurgumus.github.io/DotNetProve/topics/loops.html#f-loop-annotations).
- **Early exits.** For a search like [Increasing Triplet](https://onurgumus.github.io/DotNetProve/leetcode/increasing-triplet-subsequence.html),
  try `while not found && i < nums.Length do`. On a flag change the prover
  checks that the compiled guard exits. Check the returned answer on that
  path as well as exhaustion. Try a mismatch on the first or last item.
- **Reference tables.** For an optimized forward scan with a unit increment,
  try a [table in the spec](https://onurgumus.github.io/DotNetProve/topics/loops.html#compare-a-loop-with-a-reference-table).
  Supply one integer array for a sliding window or one per running value
  in order. Define the length, seeds and every transition. Explain why
  every allowed input admits a table within any stated bounds. Pass only
  ordinary inputs to the solution and compare its result with the last
  entry. The prover checks the initial values and the compiled updates.
- **Growing and shrinking buffers.** For a counted scan into a fresh
  character or integer array, give the spec the live size after each
  operation, including the initial zero. At an arbitrary input index,
  check that [the corresponding entry survives](https://onurgumus.github.io/DotNetProve/topics/loops.html#tracking-a-surviving-entry)
  unless a later size drops to or below its slot. Justify why the table
  exists for all allowed inputs. Test cancellation followed by slot reuse.
- **Rolling rows.** For [two nested forward loops](https://onurgumus.github.io/DotNetProve/topics/loops.html#reusing-one-row-in-nested-loops)
  reusing a fresh integer buffer, put a flat reference table in the
  spec. Use one power-of-two row stride, specify the edges and every
  interior transition, and leave padding free. Check that the stride
  covers the widest row and every legal input admits a table. For
  unit increments from index one, the prover can infer a current prefix,
  a previous suffix and one saved diagonal. Check both widths.
- **Shrinking intervals.** For a read-only search with two moving integer
  bounds, compare the final answer to a single target in the spec. If
  the target reaches the search indirectly, the prover can try keeping
  it between the bounds and checking that their distance decreases.
- **Ordinal string ranges.** For a [prefix query](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#ordinal-prefix-queries),
  exclude null entries and compute an arbitrary expected row before calling
  the implementation. Use `Order(StringComparer.Ordinal)`, a captured prefix
  with `StartsWith(prefix, StringComparison.Ordinal)` and optional `Take`.
  Check the row count and `SequenceEqual`. Keep the two endpoint scans in
  separate helpers. A failed invariant alone leaves the result open.
- **Search and fill.** Try a direct prefix claim for a Boolean scan or
  an integer search with a stored stopping value. For a backward search
  that jumps over blocks, observe an arbitrary index in the spec. Check
  the threshold across each block and the entire skipped suffix at that
  same index, including ties. For a fresh integer
  output filled from index one, inference can check the unchanged first
  cell, earlier assignments and the bound `0 <= output[i] <= i`.
- **Reference helpers.** When a proof builds a table before a rolling scan,
  keep the helper separate with `[<MethodImpl(MethodImplOptions.NoInlining)>]`
  from `System.Runtime.CompilerServices`. Prove the table recurrence and
  compare the solution with the final entry. A failed inference or skipped
  helper leaves the claim open.

## Bounds and induction

For loops and recursion, distinguish an explicit input bound from induction.
For [recursive array updates](https://onurgumus.github.io/DotNetProve/topics/recursion.html#a-saved-counter),
a method-level `Prove.Modifies` and a single signed 32-bit or 64-bit
`Contract.OldValue` in the postconditions can supply a termination
measure. Check that every recursive call decreases it without going
negative. Try omitting the update. Use `Prove.Decreases` for multiple
snapshots or another measure. F# list parameters keep the list rules.

For [string induction](https://onurgumus.github.io/DotNetProve/topics/recursion.html#string-induction),
give a helper with one string parameter a postcondition. Check that
every recursive call receives a shorter, non-null string. Try removing
zero characters to test termination and removing the wrong character
to test the result. Use `Prove.Decreases` when another argument measures
progress or there are multiple string inputs.

For paired runs, state the relation between corresponding characters
with `Contract.ForAll`. Check it again at the recursive call on the
shorter strings. For a [fixed-size cut](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#removing-a-range)
the prover tries the predicate on both sides of the cut. In optimized F#,
a temporary can cross a branch if every path to its use assigns it first.
Check the base case against both outcomes. Report any separate argument
connecting a paired simulation to the public method.

To [compose recursive results](https://onurgumus.github.io/DotNetProve/topics/recursion.html#reusing-a-recursive-result),
put `Deterministic` and `NoThrow` on a contracted static query from one
string to `bool` or `int`. Let length supply its measure. Use a separate
lemma whose `Ensures` relates the two query results. To connect a loop
execution to a recursive lemma, evaluate the query on the shorter string
before applying the lemma to that same string. Check every dependency
at the same width. A proved contract alone leaves a skipped determinism
comparison open. Treat a failure that needs an unknown recursive result as
inconclusive and replay concrete inputs where possible.

For C# `Prove.UpTo`, supply a nonnegative constant. A bound of zero still
checks empty inputs. Report the bound with the result.

For [counted C# loops](https://onurgumus.github.io/DotNetProve/topics/loops.html#counted-loops),
try optimized code without markers for a simple `int[]` fill or a
same-index assignment from an `int[]` to a fresh `bool[]` or `int[]`.
For a local `char[]` filled from strings, try a loop over `output.Length`
with `output[i]` assigned on each branch. Check the character rule
independently on the returned string. For `for (int i = 0; i < limit; i++)`,
try just the algorithm-specific invariants and any necessary write ranges.
The prover can check the counter range and remaining distance itself.
For a local `int` tested with `i > 0`, try a written invariant without
`Prove.Decreases`. The prover checks the entry upper bound and a strict
decrease on every back edge, including branches with different strides.
State the lower bound you need at exit. A step can cross zero.
For compound tests or an unsupported loop shape, supply
both the range invariant and `Prove.Decreases` explicitly.

For a [helper called on each element](https://onurgumus.github.io/DotNetProve/topics/loops.html#calling-a-helper-for-each-element)
in C# or F#, keep the array loop in the implementation and check the result
in a separate spec. Try a simple static helper with `int` arguments in
the same module. For a helper with `Ensures`, store its `int` result directly.
Check that each input meets its `Requires` and inspect the helper's own
verdict. If the result rule is too weak to prove the caller's claim, a
short replay alone cannot establish it.

When [a lambda captures the arrays](https://onurgumus.github.io/DotNetProve/topics/loops.html#when-a-lambda-captures-the-arrays),
a counted array loop can share a method with its `Contract.ForAll` check.
Keep the index local. The loop can write elements of a captured array.
Reassigning the captured reference is unsupported. Check write permissions
on the underlying array even if the loop uses a different name for it.

For [rolling prefix totals](https://onurgumus.github.io/DotNetProve/topics/loops.html#rolling-prefix-totals),
build a fresh reference table in a separate checked helper taking one
`int[]`. State its recurrence over completed slots. Call it before the
ordinary zero-based scan over the same input, then compare the returned
total with the final slot. Keep the table and input unchanged between
calls. The prover tries to relate consecutive slots to the shifting
integer locals. For a count that can increase by one per step, try two
leading zeroes and a Boolean recording whether the last iteration
increased the count. The prover checks the flag against the last two
entries. Compare the final count or a threshold decision with the table.
Verify any higher-level optimality claim separately.

For [early returns in string searches](https://onurgumus.github.io/DotNetProve/topics/loops.html#early-returns-in-string-searches),
try a zero-based read-only comparison loop without annotations. Specify
the character property independently. For a descending search with
`i > 0` and `i--`, keep a known hit `d` in the spec. State its validity
and return `Search(text) >= d` or `Search(text).Length >= d` directly.
The prover tries `i >= d` and checks every decrement. Also prove that a
reported hit is valid, including the case where no hit exists.

For [counting matching elements](https://onurgumus.github.io/DotNetProve/topics/loops.html#counting-matching-elements),
keep the optimized C# `foreach` or `for` over a non-null `int[]` unchanged.
Compare a zero-based counter with one conditional increment to
`a.Count(x => x > limit)` in a separate spec using `System.Linq`.
For an optimized F# `while` loop, open `System.Linq` and compare
with `a.Count(fun x -> x > limit)`. Keep the cursor increment after the
conditional count increment. Choose the predicate from the requirement.
Check ties by changing only the loop comparison. Include empty arrays and
keep the length unrestricted where the input contract allows it.

An outer loop invariant may call a static read-only `int[]` scan from
the same module. Use a direct helper returning `int` with local counters,
no writes to the array and no calls. For a rank search, check both
`Above(nums, low - 1) >= k` and `Above(nums, high - 1) < k`, then compare
the final rank with LINQ counts including and excluding ties.

To [track an integer through sorting](https://onurgumus.github.io/DotNetProve/reference/arrays-and-spans.html#tracking-an-occurrence-through-sorting),
save `Prove.SortedIndex(values, k)` and `values[k]` before the call for
an arbitrary valid original index. Equal values take separate positions
in original order. For a suffix of length `count`, check its bounds and
compare `position >= values.Length - count` with the original predicate.
Check shared inputs, repeated values and equality at the threshold.
Report the framework copying and sorting assumptions. An inconclusive
order check leaves the proof open.

For [fixed-size selections](https://onurgumus.github.io/DotNetProve/reference/arrays-and-spans.html#scoring-fixed-size-subsets),
specify the result with `Prove.MaxOverSubsets(n, k, score)` on the original
arrays. Require `1 <= k <= n` and length `n` for each column. Use the same
choice for `Prove.Sum(values, chosen)` and `Prove.Min(weights, chosen)`.
Keep the callback read-only and check overflow. Paired `Array.Sort` needs
separate arrays, permits ties in any order and moves both columns together.
Check that reversing or copying preserves the pairing. Include a case where
maximizing each component independently would give an unattainable result.

For a [binary search boundary](https://onurgumus.github.io/DotNetProve/topics/loops.html#checking-a-binary-search-boundary),
specify the range and both immediate neighbors in the separate spec.
Guard the first and last positions. When a search stops at adjacent
values, compare both counts with the requested rank. The prover can
infer these comparisons from a read-only pivot test. Establish ordering
separately before claiming anything about more distant positions.
For a loop mapping searches into a fresh integer array, observe one
arbitrary output position in the spec. Check both neighbors of the
returned cut, or recover it by subtracting the stored suffix length
from the searched array length.

For a [buffer that shrinks before a write](https://onurgumus.github.io/DotNetProve/topics/loops.html#checking-a-buffer-that-shrinks-before-a-write),
try three integer arrays in the spec, in order. Give the flat rows with
a constant power-of-two stride, the occupied length after each prefix
and the number kept after each inner scan. State the empty row, which
suffix is discarded, why the scan stops and how the next row is formed.
Check the result length and an arbitrary occupied slot. Explain why
the reference rows exist for every allowed input.

For the [first later match](https://onurgumus.github.io/DotNetProve/topics/loops.html#finding-the-first-later-match),
choose a start and a second arbitrary index in the spec. Put the second
index last. Check that a positive distance reaches a match in bounds and
the second index cannot be a match before it. When the distance is zero,
rule out a match at every later index. Keep both indices out of the
solution's public signature.

For a [search using a running total](https://onurgumus.github.io/DotNetProve/topics/loops.html#searching-with-a-running-total),
try a separate spec with an arbitrary candidate and a 64-bit prefix
table at that candidate. Include the initial zero, define each increment
and justify the bounds on the totals. The verifier can compare a
nonnegative running sum at the midpoint with this table when increasing
the candidate decreases the cost. Check the upper endpoint separately
if the algorithm must always return a feasible result.

For [read-only array searches](https://onurgumus.github.io/DotNetProve/topics/loops.html#read-only-array-searches),
try optimized C# without annotations for forward or backward element
tests, paired arrays scanned from either end, mirrored indices, adjacent
comparisons, tests of both neighbors, extremum selection and shrinking
intervals. Adjacent tests can compare
the bitwise AND, OR or XOR of consecutive elements with an integer constant.
Use `Contract.ForAll` to describe the processed range. For two arrays,
check both length bounds and the stopping condition. Include empty arrays, ties and aliases.
For a threshold or a comparison with the element's own index, state a
justified ordering condition with `Contract.ForAll`. Strictly increasing
integers make `a[i] > i` persist at later indices.
When the existing input conditions bound the length below the loop visit
limit, the prover can execute the scan directly and retain extra counters.
A failed inferred step or an unconfirmed loop state leaves the claim open.
During unrolling, before checking a window sum or before a quantified
retry for a suspected false return, the prover may try [short arrays](https://onurgumus.github.io/DotNetProve/topics/loops.html#short-array-counterexamples)
to find a false return. It can also check a failed inferred decrease
by looking for a repeated state from entry. For `repeats a loop state
without progress`, check the input, guard and every local written by
the loop. Replay skips these cases. A timeout or a failed inferred
measure alone leaves termination unresolved. The short search cannot
prove the claim or change its input domain. Check aliases and entry conditions.

For [nested searches over pairs](https://onurgumus.github.io/DotNetProve/topics/loops.html#nested-searches-over-pairs),
try optimized C# without loop markers when the inner loop compares each
`int[]` element with all earlier elements or with a second array and
returns early on a match. Describe the pairs independently with nested
`Contract.Exists` or `Contract.ForAll`. Check empty arrays, ties, and
shared inputs. Keep each inner witness within its own outer predicate.

For [ordered subsequences](https://onurgumus.github.io/DotNetProve/topics/loops.html#ordered-subsequences)
of length three, choose the middle index `j` with `Contract.Exists`.
Use two more existence tests over `[0, j)` and `[j + 1, values.Length)`.
Compare the Boolean result with the read-only C# scan. Try two running
endpoints initialized to `int.MaxValue` for increasing order or
`int.MinValue` for decreasing order. Use strict comparisons in the spec
and allow ties when updating endpoints. Include duplicates and a new
extreme that appears after the best pair.

For [minimum and maximum window sums](https://onurgumus.github.io/DotNetProve/topics/loops.html#minimum-and-maximum-window-sums),
try a read-only C# loop over an `int[]` with a fixed inner width of one
through eight and a `long` sum. Check the seed when the array is too
short. Otherwise use `Contract.ForAll` for the bound and `Contract.Exists`
for a window that attains it. Widen the first summand before adding.
Include ties, negative sums and a winner in the final window.

When [choosing a score](https://onurgumus.github.io/DotNetProve/topics/loops.html#choosing-the-smallest-or-largest-score),
keep the source and reduction separate. For symbolic input, use one
`Prove.Min` or `Prove.Max` per source kind in the proof before the scan.
Both reductions can share a source when the length is known and at most
eight and any window width is known. Check the individual verdicts.

For [minimum and maximum character counts](https://onurgumus.github.io/DotNetProve/topics/loops.html#counting-characters-in-a-window),
use `var counts = Prove.Count(Prove.Windows(text, width), "aeiou");` in C#
or `let counts = Prove.Count(Prove.Windows(text, width), "aeiou")` in F# and
take `Prove.Max(counts)` or `Prove.Min(counts)` before the implementation
call. Choose the actual literal set, independent of the
implementation. Establish `1 <= width && width <= text.Length`. Try the
ordinary zero-based loop with a rolling count and a conditional assignment
to the best count. Start at zero for a maximum or the width for a minimum.
Check repeated characters, a first departure, ties and
a final winner. The two-character retry can only confirm a failure.

For [rolling integer sums](https://onurgumus.github.io/DotNetProve/topics/loops.html#summing-integer-windows),
choose `1 <= k && k <= values.Length`. In the C# spec use
`var sums = Prove.Sum(Prove.Windows(values, k));` or in F# use
`let sums = Prove.Sum(Prove.Windows(values, k))`. Reduce with
`Prove.Max(sums)` or `Prove.Min(sums)` before calling the solution.
The prover checks that each entry times the width fits in `int`. Include
`[NoOverflow]` for the actual updates. Start the best sum at
`int.MinValue` for a maximum or `int.MaxValue` for a minimum. Only
compare complete windows. Test an all-negative maximum and a width of one.

For [variable-width windows](https://onurgumus.github.io/DotNetProve/topics/loops.html#variable-width-windows)
with an occurrence limit, choose any legal interval `[a, b)` in the spec.
Use `values.AsSpan(a, b - a).Count(key)` before the read-only C# scan.
Require the result to cover every affordable competitor. Check bounds
and use `Contract.Exists(0, values.Length - width + 1, j =>
values.AsSpan(j, width).Count(key) <= budget)` for attainment.
A single slide can leave the final window over budget. For one mandatory
deletion, restore the original width by adding one to the result.

For other rolling totals, use explicit invariants. Check the running total at an arbitrary step,
record a feasible winning interval and compare it with an arbitrary
competitor. For an average, establish the winning integer sum first.
Compare the public result to the `double` quotient with the same nonzero
width. Include a negative winner and a quotient that requires rounding.

For [backward merge and sorted array compaction](https://onurgumus.github.io/DotNetProve/topics/loops.html#merging-and-compacting-sorted-arrays),
try optimized C# without loop markers. State prefix order in the spec with
`Contract.ForAll`. Check merge multiplicities using an arbitrary cutoff.
For compaction, compare membership of an arbitrary value before and
after the call and check strict output order. A failed inferred invariant
alone leaves the claim unresolved.

For an unbounded claim, look for an invariant preserved by each step and a
decreasing measure. For scalar field updates in a loop, try proving
untouched fields unchanged with just the counter invariant. Check whether
an earlier iteration can enable a write, including through an alias.
Specify facts about fields that can change in the invariant.
See the [proof patterns](https://onurgumus.github.io/DotNetProve/concepts/proofs.html).

For [explicit loop annotations and conditions](https://onurgumus.github.io/DotNetProve/topics/loops.html#compiler-settings-and-limits),
use checked integer addition, subtraction or multiplication when the signed
interpretation matters. Check the first and last evaluations. For example,
`checked(i - 1)` gives `-1` for signed zero, while `checked(i - 1u)` overflows
for unsigned zero.

For [signed prefix sums](https://onurgumus.github.io/DotNetProve/topics/loops.html#signed-prefix-sums),
call `Prove.PrefixSums(input)` before the solution in C# or F#. The
helper uses checked addition. With older annotations, fill a fresh
`int[input.Length + 1]` from zero in a separate helper. Keep both arrays
unchanged. For a maximum, use `Contract.ForAll` to bound every sum by the
result and `Contract.Exists` to require equality somewhere. Include slot
zero. Reverse the inequality for a minimum.
For a balance search, compare `sums[i]` with `(long)sums[n] - sums[i + 1]`
and rule out earlier matches with `Contract.ForAll`. Give the actual length
and element ranges for `[NoOverflow]`. Check each verdict.

For explicit bounds in both directions, use `Math.Abs((long)total)` for an
`int` accumulator.
The .NET loop checker accepts `Math.Abs(int)` and `Math.Abs(long)` in explicit
annotations and conditions. Each overload can throw on its own minimum
value. Widen the argument before calling `Abs`, or prove the minimum
unreachable before the call.

For an inconclusive quantified loop check with one input array, the prover
may [try length one](https://onurgumus.github.io/DotNetProve/leetcode/prover-gaps.html#finding-a-missed-first-pivot)
to find a counterexample. This cannot establish a proof. For a failure
marked `under invariant`, confirm the input by running the method from entry.

For [reversing selected characters](https://onurgumus.github.io/DotNetProve/topics/loops.html#reversing-selected-characters),
use a literal set and choose any valid `i` and `j`. Before the C# scan,
compare `text.AsSpan(0, i).CountAny(set.AsSpan())` with
`text.AsSpan(j + 1).CountAny(set.AsSpan())`. If both positions are selected
and the counts agree, require `result[i] == text[j]`. Check length and
unchanged unselected positions separately. Try two inward cursors writing
to a local `char[]` copy. A short replay can only establish failure.

For a [backwards word scan](https://onurgumus.github.io/DotNetProve/topics/loops.html#copying-words-in-reverse-order),
choose one valid non-separator position in the C# spec. Use
`text.LastIndexOf(separator, p) + 1` for the start, then
`text.IndexOf(separator, p)` for the end, replacing −1 with the
string length. Compute offsets with an ordinary forward loop counting
non-separators plus run starts. Check the length, the observed character
and the preceding separator. Cover empty and separator-only inputs
separately when legal. Try a countdown with a forward span copy directly
in the body.

For [repeated text](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#repeating-text),
compare a constructed string against `string.Concat(Enumerable.Repeat(unit, count))`.
Try a zero-based counted loop with a helper returning the cursor after
`unit.AsSpan().CopyTo(buffer.AsSpan(cursor))`. Check zero and empty blocks
when legal. A proof of one expansion or a fixed nesting shape still leaves
general parsing open.

For [span temporaries in annotated loops](https://onurgumus.github.io/DotNetProve/topics/loops.html#span-temporaries),
try the slice and member call directly in the loop body. Each load of a
changed span local, including taking its address, must follow a store in
the same basic block. Check the destination size and write range. A span
carried between iterations can still cause a skip.

For [in-place run encoding](https://onurgumus.github.io/DotNetProve/topics/loops.html#in-place-run-encoding),
choose any maximal run and any valid encoded position. Before writing,
call a C# helper returning the expected character given the array, start,
exclusive end and position. Count completed runs' output slots up to each
boundary with a read-only loop and a width helper using constant thresholds.
Check the total length and the character at the predicted offset. A length
check alone misses incorrect digits.

For a [full-width product](https://onurgumus.github.io/DotNetProve/topics/integer-overflow.html#full-width-products)
of two 32-bit factors, use `Math.BigMul(int, int)` or `Math.BigMul(uint, uint)`.
For [running products](https://onurgumus.github.io/DotNetProve/topics/loops.html#running-products),
choose any valid slot k. Before calling the implementation, multiply from
one in a C# helper stopping just before k. For the right side, count down
from the array length through k + 1, decrementing before the read. Keep
the input unchanged. Compare the slot to the expected product. Check
exactness of one multiplication separately and report the bounds required
for the prefixes, suffixes and output. Wrapped equality alone establishes
only the low bits.

For an [extremum over index pairs](https://onurgumus.github.io/DotNetProve/topics/loops.html#maximum-score-over-pairs),
compare the scan with a C# helper taking one `int[]` and looping over
`i = 0 .. Length - 1` and `j = i + 1 .. Length - 1`. Update a single best
value with `Math.Max(best, Score(values, i, j))` or `Math.Min`. Choose an
initial value that cannot beat a real candidate. Handle inputs with fewer
than two entries according to the domain. Use a static, straight-line
integer score. Compute the reference result first and leave the array
unchanged. In a two-pointer scan, check why removing either endpoint of
an optimal pair implies that the best has already reached the optimum.
A short retry can refute a claim, never prove it.

When [comparing areas](https://onurgumus.github.io/DotNetProve/leetcode/prover-gaps.html#comparing-areas)
in a loop, check `NoOverflow` and establish nonnegative factor bounds.
If the factors together need at most 31 bits, their product fits in a
signed `int`. Comparing factors alone is unsafe for negative inputs or
wrapped products. Try a negative factor and a product just above the limit.

For [disjoint pairs](https://onurgumus.github.io/DotNetProve/topics/loops.html#counting-disjoint-pairs)
with partners `target - value` or `mask ^ value`, use a dictionary of
unmatched occurrences. Build an independent table of prefix optima
in a helper taking the input array and target. Count earlier occurrences
with `values.AsSpan(0, i).Count(key)` and handle equal partners separately.
Compare the result with the final entry. Test a missing decrement on
three arrivals to expose reuse of a partner.

For quantified dictionary loops, separate simple index bounds from the
array predicate. The [reachability check](https://onurgumus.github.io/DotNetProve/leetcode/prover-gaps.html#finding-an-input-for-a-dictionary-loop)
can try short input arrays before the full search. Report the full proof
domain and treat an unresolved entry check as a skip.

## Linked lists

For a [chain copied into a list buffer](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#copying-values-in-order),
build the chain in the spec by prepending each input value in reverse index
order. Call the public reader directly on that builder and compare its result
with the original array. This covers nonempty finite chains of integers on
32- and 64-bit targets. Keep empty cases when allowed and report them as
unresolved if necessary. Use node snapshots for identity claims.

For [mutable linked nodes](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#linked-node-identity-and-order),
use `Prove.Assume(Prove.Acyclic(head, nameof(Node.Next)))` only for a justified
acyclic domain. Include null. Save `var before = Prove.Nodes(head);` before
calling the actual method. For reversal return
`Prove.SameNodes(result, before.Reverse())`. This checks identities even with
duplicate values. You can also save `var expected = Prove.Nodes(head).Reverse();`
before the call. Supported projections can use locals on either side of
the call. Always capture the input identities first. Test a two-node
chain whose original head becomes the tail. The node markers throw at
runtime. Treat a failed induction as unresolved and check any reported
short chain by reference identity.

For [F# reversal](https://onurgumus.github.io/DotNetProve/leetcode/reverse-linked-list.html),
use mutable node fields, `nameof head.next` and `open System.Linq`.
Save `let before = Prove.Nodes(head)` before rewiring links and check
`Prove.SameNodes(result, before.Reverse())`. Use `obj.ReferenceEquals(node, null)`
for reference null tests. For a read-only lookup compare the result with
`nodes.ElementAtOrDefault(index)` using `obj.ReferenceEquals` too. Test two
distinct nodes with equal values and check which one was returned.

For [reordered segments](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#reordering-chain-segments),
compose `Take`, `Skip`, `TakeLast`, `SkipLast`, `Reverse` and `Concat` on the
saved snapshot. Use nonnegative constant counts. For `Take` and `Skip` you
can also use `before.Count() / d` for a positive constant `d`. To remove
the later middle, set `m = before.Count() / 2` and check against
`before.Take(m).Concat(before.Skip(m).Skip(1))`. Moving the last node to
the front gives `before.TakeLast(1).Concat(before.SkipLast(1))`. Check
two nodes for lost links and three for the direction of rotation. For a loop
reversing a suffix after two nodes, try
`before.Take(2).Concat(before.Skip(2).Reverse())`. Include a chain long
enough to exercise the final join. A direct recursive call needs a strict
suffix and a full permutation spec.

For [short prefixes and regularly spaced nodes](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#short-prefixes-and-regularly-spaced-nodes),
use `before.Take(3).Reverse().Concat(before.Skip(3))` for a three-node
prefix reversal. Include a fourth node to check the join. For odd
positions use `before.Where((_, i) => i % 2 == 0)` with `SameNodes`.
For stable groups, concatenate two such filters with the same step
and distinct offsets. In F# use `before.Where(fun _ i -> i % 2 = 0)`.
Check both odd and even lengths and the null tail. Snapshot indices
are mathematical. Keep the input length unrestricted when a counted
walk exceeds the analysis limit and report the skip.

For [adjacent exchange or stable grouping](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#adjacent-nodes-and-stable-groups),
compare with `SameNodes`. For exchange, use the same saved array for
indexed `Select` and the guarded partner index `i ^ 1`. For grouping,
save `Nodes(head).OrderBy(n => n.Key >= pivot).ToArray()` before the call.
Test ties, empty groups and an odd final node.

For [read-only node selection](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#selecting-a-node-by-position),
compare the returned reference with `nodes.ElementAtOrDefault(nodes.Count() / 2)`
for the later middle or use `(nodes.Count() - 1) / 2` for the earlier one.
Use a saved `Prove.Nodes` snapshot. Check null, a singleton and two distinct
nodes with equal values. Snapshot counts are mathematical lengths. Keep
claims about executable LINQ overflow separate.

For [linked-list cycle detection](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#detecting-cycles-in-linked-lists),
use `bool expected = !Prove.Acyclic(head, nameof(Node.Next));` and compare
the method result with `expected`. Keep cyclic inputs in scope by omitting
any acyclicity assumption. Check null, a self-loop, a prefix leading to a
cycle and a chain of distinct nodes with equal payloads. A repeated concrete
state can show nontermination. A failed induction leaves the claim open.

For [two chains with possible sharing](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#shared-tails-in-linked-lists),
assume acyclicity separately for each input on the same link. Keep identical
heads, disjoint lists and shared suffixes in the domain. For read-only queries
use `Prove.Nodes` with LINQ set operations and `ReferenceEqualityComparer.Instance`,
then `FirstOrDefault` or `LastOrDefault`. Compare references. A repeated state
can witness nontermination. A failed induction alone leaves the result open.

For [merging sorted chains](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#merging-sorted-linked-lists),
assume acyclicity on each input, `Prove.Disjoint(a, b)` only if justified,
then `Prove.Sorted` on each using the same signed integer field. Save
`Prove.Nodes(a).Concat(Prove.Nodes(b))` before the call. Check both
`Prove.Sorted` and `Prove.SameNodeSet` on the result. Include equal keys
and empty inputs. If sharing is allowed, check a shared singleton before
claiming the method terminates with a valid chain. For [direct recursion](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#recursive-calls-on-disjoint-chains),
use the same spec. Check that each call receives disjoint chains of smaller
total length. For [multiple calls](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#ownership-across-recursive-calls),
track the original nodes behind each result. Reusing an old head or
accessing links inside a result can leave the proof open. Report the
assumption of sufficient stack space.

For [linked-list sorting](https://onurgumus.github.io/DotNetProve/topics/linked-lists.html#sorting-a-linked-list),
assume acyclicity and keep unsorted inputs in scope. Save `Prove.Nodes`
before the call and check `Prove.Sorted` and `Prove.SameNodeSet` on its
result. Include duplicate keys and a descending pair. For insertion sort,
check a reversed comparison on `[1, 0]` and a lost prefix on `[0, 1]`.
The spec allows either order for ties. For merge sort, check the helper
as part of the caller proof. A part passed directly to the helper must
be provably a singleton. A failed helper induction alone leaves the
caller unresolved. Report stack and allocation assumptions.

## Trees

For [binary tree transformations](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#binary-tree-identity-and-mirroring),
use `Prove.IsTree` only when cycles and shared children are excluded.
Snapshot with `Prove.TreeNodes` before mutation. For inversion, name left
then right in `IsTree` and use
`Prove.PermutedChildren(result, before, nameof(Node.Right), nameof(Node.Left))`.
The sources apply at every node, including nodes with a missing child. Include
a tree of depth three to expose a swap that only changes the root.

For [child permutations](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#rearranging-children-at-every-node),
name two to eight distinct child fields in `Prove.IsTree`. Snapshot
`Prove.TreeNodes` and pass the original source field for each output
slot to `Prove.PermutedChildren`. Test a sparse tree with a grandchild
to detect repeated visits through aliases. Report the assumption of
sufficient call stack.

For [array or list children](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#trees-with-array-or-list-children),
use `Prove.IsTree(root, nameof(Node.Children))` only when every node has
a non-null collection and non-null children have unique paths. Snapshot
`Prove.TreeNodes` before the call. Use
`Prove.PermutedChildren(result, before, ChildOrder.Reverse)` or
`ChildOrder.Original` to preserve slots. Existing `Mirrored` and `SameTree`
checks mean the same thing.
Include null slots, a child with two distinct leaves and an empty root.
Report the stack assumption and any unresolved traversal step.

For [indexed child edits](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#editing-child-collections),
use `ChildInserted`, `ChildRemoved`, `ChildReplaced` or
`ChildRemovedAtEveryNode` with a `TreeNodes` snapshot. For insertion or
replacement, check that `IsTree` on both inputs and `DisjointTrees` are
justified, including separate mutable lists. Keep invalid positions in
scope unless the caller guarantees a valid slot. Include insertion at
the end and a missing slot at the parent that exists in a descendant.
For `NoOverflow`, check slot zero with any unsigned index arithmetic.
Restoring the final index can hide an intermediate wrap.
Report the assumptions of successful growth and sufficient stack.

For [subtree moves](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#moving-a-subtree),
use `IsForest`, snapshot both parents with `ForestNodes` and check
`ChildMoved`. Confirm that every node owns its list. Test reordering
within one parent using the index after removal, and a move under a
grandchild that must leave both lists unchanged. Only assume
`DisjointTrees` or `CanMoveChild` when guaranteed by callers. Report
unresolved search induction, stack and growth assumptions.

For [preorder flattening](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#flattening-a-tree-in-preorder),
save a root-first recursive traversal before the call. Check every node
by identity, every null left link and the final null tail. Include a
left child with its own right child. Report the stack and allocation
assumptions. An unrecognized iterator leaves the check open.

For [binary search tree validation](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#strict-in-order-tree-keys),
assume only `Prove.IsTree`. Compare the validation result with
`Prove.StrictlyIncreasingInOrder(root, nameof(Node.Key))`. Include invalid
trees, a duplicate, a grandchild that violates an ancestor bound and
both integer extremes. The recursive check assumes sufficient stack.
A failed induction about the helper leaves the claim open.

For [read-only tree aggregates](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#read-only-tree-aggregates),
assume only `IsTree` on two links. Save `TreeKeys` for a signed threshold
comparison with `All` or `Any`, or use `DefaultIfEmpty` before `Min` or
`Max`. To count nodes including duplicate keys, use a recursive preorder
iterator with `LongCount` and an inline predicate on the current links.
Check the empty case and one-sided trees. Recursive calls must descend
and preserve the threshold. Report stack and allocation assumptions.
A failed induction without a concrete tree leaves the claim open.

For [two recursive tree queries](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#comparing-two-recursive-tree-queries),
keep the `Int64` reference in the spec file. After `IsTree`, save the
reference result on the same nullable root, assume a justified constant
upper bound on it and compare the widened public `Int32` result with it.
The reference must return zero on null and stay between zero and the
subtree size. Every recursive call must descend to a child. Test a
one-sided tree and a repeated child call. State the stack assumption.

For [a stack traversal](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#comparing-a-stack-traversal-with-recursion),
compare the public method to a recursive sum or maximum in a separate spec.
Use `IsTree`, a recursive `Int64` node count and separate justified lower
and upper bounds on the count. The current check needs a nonempty tree.
Match the initial one or two integer arguments from the root stack item.
Test passing a stale value to only one child. An inconclusive induction
is unresolved even if every short tree passes.

For [postorder searches](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#finding-the-first-match-in-postorder),
use `IsTree` with two links, bound `PostOrder(root).LongCount()`, and
justify exact node types and ordinary identity equality. Establish that
both targets occur and are distinct. Compare the public result by identity
with `First` over `PostOrder` in a separate helper. Use `Contains` on
each candidate's subtree. Test equal values, an ancestor target and
reversed children. Report allocation assumptions and any unsupported
schedule or unresolved state space.

For [counting matches along a branch](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#counting-matches-along-a-branch),
compare the tree query with a recursive reference using LINQ `Count`
on an immutable history and `Append` for both children. Assume `IsTree`
and a justified upper bound on the recursive `Int64` size. Start the
reference with zero and a singleton zero history. Check the actual
dictionary lookup, updates and restoration through the public method.
Test duplicate keys and a missing decrement between siblings. Report
stack and allocation assumptions and any unresolved induction.

For [ordered traversal values](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#comparing-traversal-values),
use `IsTree` for each nullable root, then a verified recursive `Int64`
count with separate positive and upper bounds for each tree. Compare a
returned array to `Prove.TreeValues(root, key, TreeOrder.PreOrder)` or
`TreeOrder.Leaves` using `Enumerable.SequenceEqual`. For a Boolean
comparison of two trees, compare the result with sequence equality of
the snapshots. Allow shared nodes between trees. Test a missing child
and duplicate keys. Reversing both sequences preserves equality. Report
heap and stack assumptions and any unresolved ordering checks.

For [a queue traversal by level](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#reading-a-tree-by-level),
assume `IsTree` with both child links in traversal order. Save
`TreeLevels(root, key)` and bound the sum of row lengths using a 64-bit
selector. Compare the public list with the first or last value per row.
For the earliest minimum or maximum row sum, assume nonempty rows before
the count bound, then bound the values and use `Array.IndexOf` plus one.
Justify all bounds. Try reversing child order or changing a strict
comparison on ties. Report the allocation assumption.

For [membership in an unordered tree](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#searching-an-unordered-tree),
assume only `IsTree`. Compare the read-only query with `TreeKeys` membership
computed before the call. Direct recursive calls must keep the key and
descend to a child. Include duplicates, a match in the second subtree and
an out-of-order child. Report the stack assumption.

For [rotations that preserve ordered keys](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#preserving-keys-during-a-rotation),
assume `IsTree` and strictly increasing keys on a nullable root. Save
`TreeKeys` before the call. Check strict order and compare the unchanged
snapshot with the returned root's keys using `SetEquals`. Include a
nonempty middle subtree. This verifies key preservation. A particular
new root or balance condition needs a separate check.

For [binary search tree search and insertion](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#searching-and-inserting-keys),
assume `IsTree` and strictly increasing in-order keys. Take `TreeKeys`
before the call. For a read-only search loop, compare the answer with
`Contains(key)` on the snapshot. For a node result, compute
`present` from the snapshot first. Check
`result == null ? !present : present && result.Key == key` in C# or
`if obj.ReferenceEquals(result, null) then not present else present && result.Key = key`
in F#. The loop must return the matching cursor or null. Try a hit
below the root to detect a search that returns the original root.
For recursive insertion, call `Add(key)`
on the snapshot before the call and check strict order and `SetEquals`
on the result. Include duplicate requests and empty inputs. Report the
stack and allocation assumptions for insertion.

For [binary search tree deletion](https://onurgumus.github.io/DotNetProve/topics/binary-trees.html#removing-a-key-from-a-binary-search-tree),
assume a tree with strictly increasing in-order keys. Snapshot `Prove.TreeKeys`
before mutation and call `Remove(key)` on that snapshot. Check both strict
ordering and set equality on the returned tree. Include absent keys and
roots with two children. A set alone hides duplicate replacements. When
both children change, check that their results stay separate. Report the
assumption of sufficient call stack.

For [F# deletion](https://onurgumus.github.io/DotNetProve/leetcode/delete-node-in-a-bst.html),
use `Prove.IsTree` and `Prove.StrictlyIncreasingInOrder` on the input.
Apply `expected.Remove(key) |> ignore` to the saved key set. Check
`Prove.StrictlyIncreasingInOrder` again on the result as well as `SetEquals`.

## Tries and grids

For [array-backed tries](https://onurgumus.github.io/DotNetProve/topics/prefix-sets-and-grids.html#prefix-sets),
use `Prove.PrefixSet<T>` alone in a parameterless static void spec. In F#
use a module function such as `let PrefixTree () = ...` and an explicit
string index in the [trie implementation](https://onurgumus.github.io/DotNetProve/leetcode/implement-trie.html).
Name insertion, exact search and prefix search in that order. State the
inclusive alphabet and maximum length. This checks nonempty keys over sequential
histories from a fresh instance. Test a proper prefix before insertion
and check that inserting it preserves a longer word. Inspect the history
verdict separately from constructor initialization. The marker throws at runtime.

For [read-only integer grids](https://onurgumus.github.io/DotNetProve/reference/arrays-and-spans.html#read-only-square-grids),
start an optimized static Boolean spec with `int[][] grid` in C# or
`(grid: int[][])` in F#. Follow it only with `int` observers. State the
outer length bounds. For a square use
`Prove.Assume(Contract.ForAll(0, grid.Length, r => grid[r] != null && grid[r].Length == grid.Length));`.
For jagged arrays check each row before accessing its length or cells.
Both indices need proofs. Cells are arbitrary integers and rows can
alias. Writes and row identity comparisons are unsupported.

For [frequency tables](https://onurgumus.github.io/DotNetProve/topics/loops.html#frequency-tables),
build a reference table before calling the solution. Use an ordinary
zero-based loop filling a fresh constant-size `int[]` with
`counts[i] = text.AsSpan().Count((char)('a' + i));` or
`counts[i] = values.AsSpan().Count(-1000 + i);`. Import `System`.
Choose the actual key range and state input constraints separately.
Try a solution helper incrementing `counts[input[i] - first]` on a
zeroed table. For a single value use `values.AsSpan().Count(value)`.
Check the actual per-width verdicts. A short retry can confirm a bug but
cannot prove the unbounded case.

For [presence tables](https://onurgumus.github.io/DotNetProve/topics/loops.html#presence-tables),
choose an arbitrary key in the spec and use `input.AsSpan().Count(key) > 0`
before the call. Try a fresh local `bool[]` and `seen[input[i] + offset] = true`.
A second helper can scan one or more flag arrays of the same constant length
and append `i - offset` to a local buffer when the tests pass. Check
membership with `Contract.Exists` and strict order with `Contract.ForAll`
on the returned row. A known array viewed as `IList<int>` supports these
reads. Unknown implementations and writes in predicates can cause skips.

For [ordered matches](https://onurgumus.github.io/DotNetProve/topics/loops.html#ordered-matches),
compute a reference table in a C# helper before calling the greedy scan.
For strings, start with `possible[0] = true` in a `bool[s.Length + 1]`.
For each text index `j`, count `i` down from `s.Length` to one and set
`possible[i] = true` if `s[i - 1] == t[j] && possible[i - 1]`. Compare
the final slot with the result. Descending order prevents reuse.
For two integer arrays a direct comparison such as `jobs[i - 1] <= slots[j]`
also works. The guide shows how to omit the empty slot for maximal arrays.
Use one symbolic table per proof and a read-only greedy scan with one
matched counter. Test empty inputs, repeated items and a missed requirement.

For [stable in-place compaction](https://onurgumus.github.io/DotNetProve/topics/loops.html#stable-in-place-compaction),
choose any valid input index `k` in the C# spec. Before the call save
`values[k]`, `k - values.AsSpan(0, k).Count(skip)` and
`values.Length - values.AsSpan().Count(skip)`. The prefix span
starts at zero and has length `k`, excluding index `k`. Check each retained value at its saved rank and
each output slot beyond the retained prefix against `skip`. Try a
zero-based scan with one write cursor and no annotations first.

For [counting ordered pairs](https://onurgumus.github.io/DotNetProve/reference/arrays-and-spans.html#count-ordered-pairs),
write a C# helper with two zero-based loops over `grid.Length` and
`total += Predicate(grid, r, c) ? 1 : 0;`. Use a static read-only Boolean
predicate and compute the expected sum before the implementation call.
Inference checks both the reference addition and a conditional increment.
The side must be provably at most 46,340. A small-square retry in C# or F#
can find a bug but cannot establish the general claim.

For [interval packing and covering](https://onurgumus.github.io/DotNetProve/reference/arrays-and-spans.html#interval-packing-and-covering),
start with `Prove.Assume(Prove.Intervals(rows, limit))` for one to
`limit` pairs with strictly increasing endpoints within each pair.
Use `Prove.PackingAndCover(rows, bounds, count)` with the public call
or its complement in the row count. Use `IntervalBounds.OpenClosed`
when touching intervals are disjoint and `IntervalBounds.Closed`
when they intersect. Check duplicates, ties and a shared endpoint.
Report the framework sorting, mapping and allocation assumptions.
A skipped induction leaves optimality unresolved.

For [graph traversal](https://onurgumus.github.io/DotNetProve/topics/prefix-sets-and-grids.html#searching-a-graph),
use `IsAdjacencyList(graph, limit)` for directed lists. Compare with
`ReachableFrom(graph, 0).Count` or its equality with the vertex count.
Use `IsUndirectedMatrix(graph, limit)` and `ComponentCount(graph)` for
symmetric binary matrices. Justify the positive vertex limit. Report the
stable collection and allocation assumptions. Check cycles, repeated
edges, isolated vertices and an edge pointing the wrong way. A skipped
induction leaves the claim open even if the short graphs all pass.

For [tree edge lists](https://onurgumus.github.io/DotNetProve/topics/prefix-sets-and-grids.html#counting-edges-in-a-rooted-tree),
justify `IsTree(n, edges, limit)` on the undirected input. Compare the
query with a separate LINQ count using `TreeParents(n, edges, 0)`.
Check both directions on a single edge and shuffle vertex labels and
rows. A general graph with cycles needs a different argument.

For [grid distances](https://onurgumus.github.io/DotNetProve/topics/prefix-sets-and-grids.html#shortest-distances-on-a-grid),
justify the positive `Rectangular` limits and take the `Distances` snapshot
before calling the method. Use orthogonal adjacency. For a character
grid assume `IsCell` and take the least positive boundary distance.
For an integer grid justify `DisjointRows`, select the initial sources
and targets with `Cells`, and check for −1 before taking the maximum.
Test an isolated target, an empty target set and a missing direction.
Report the allocation and row independence assumptions.

For [connected components](https://onurgumus.github.io/DotNetProve/topics/prefix-sets-and-grids.html#counting-connected-components),
start a single-input C# spec with `Prove.Assume(Prove.BinaryGrid(grid, maxRows, maxColumns))`.
Use justified dimension limits. Select the intended value with
`Prove.Cells(grid, '1')` or `Prove.Cells(grid, '0')`. Before the optimized traversal,
query `Prove.ComponentCount(cells, Adjacency.Orthogonal)` for shared sides
or use `Adjacency.EightWay` if corners also connect. Derive this choice from
the requirement. A diagonal pair distinguishes the rules. A mismatch between
the offsets and the spec leaves the proof unresolved. Check duplicate visits.
For flat visited storage use `new bool[rows * cols]` with the same
`row * cols + column` indexing for every read and write.
Grid markers throw at runtime. A skipped traversal or failed induction
leaves the count unresolved.
