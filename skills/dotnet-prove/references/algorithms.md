# Loops and data structures

## F# algorithm proofs

From a DotNetProve checkout, run `python3 examples/algorithms/check.py --fsharp HouseRobber`.
Drop the problem name to run all [F# walkthroughs](https://onurgumus.github.io/DotNetProve/leetcode/#run-the-f-collection).
Omit `--fsharp` to run a named C# example. Both languages use the same
runtime cases. Check each named claim at 32 and 64 bits independently.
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
build a fresh `int[input.Length + 1]` in a separate optimized C# helper.
Fill `sums[i + 1] = sums[i] + input[i]` from zero and return the array.
Call it before the solution. Keep both arrays unchanged. For a running
record, compare with `sums.Max()` or `sums.Min()`, including slot zero.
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

## Adjacent collisions

For [ordered survivors](https://onurgumus.github.io/DotNetProve/reference/arrays-and-spans.html#adjacent-collisions)
use `SignedLine` only for nonzero signed inputs with justified length and
magnitude limits. Compare the full public result with `CollisionSurvivors`.
Use an indexed scan, a fresh list as a stack and pure direction and score
helpers. Check an equal pair, a diverging pair and a surviving arrival
that must retry against a second top. A skip leaves the scan unresolved.

## String traversals

For [nested repetitions](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#nested-repetitions)
use `EncodedText` with justified limits on encoded length, count and output,
then compare the public result with `DecodedText`. Test the saved parent
and child order on nested blocks and verify that each copy advances.
For [two-party turns](https://onurgumus.github.io/DotNetProve/reference/text-and-numbers.html#two-party-turns)
use `TwoPartySeats` and `OptimalParty` for a nonempty R/D seating with a
justified length bound. Reverse the head comparison to test the claim.
Check the public verdict separately from any arithmetic helper verdicts.

## Ordered selection

For [ordered selection](https://onurgumus.github.io/DotNetProve/reference/arrays-and-spans.html#ordered-selection)
check the entire result with the matching pair of markers. Use justified
literal bounds. For paired nonnegative arrays use `ScoredPairs` and
`MaximumScore`. Keep the sum and product wide. For positive worker costs
use `HiringWindow` and `HiringCost`. Test a tie that changes the next hire.
For ordinal product suggestions use `ProductSearch` and `PrefixSuggestions`.
Check the rows after a prefix stops matching and preserve the original
products for runtime comparisons because the solution sorts in place.

## Backtracking

For [backtracking with a shared buffer](https://onurgumus.github.io/DotNetProve/topics/recursion.html#backtracking-with-a-shared-buffer),
pair `KeypadDigits` with `KeypadWords` (zero to four digits 2–9), or
`DigitSumInput` with `DigitSubsets` (size 2–9, target 1–60). Assume the
domain, then return the result marker with the original inputs and the
direct public call on a fresh receiver. Use static recursive helpers
and preserve calls in optimized F#. Check the full result as well as
the scalar helpers. Try dropping a letter or omitting the first digit.
A skipped recursive step leaves completeness unresolved.

## Checked projections

For [public methods that prepare arrays](https://onurgumus.github.io/DotNetProve/reference/arrays-and-spans.html#checked-projections),
call a static `[ProofProjection]` adapter directly from a Boolean spec.
Use `ChainWithValues` for a chain snapshot, `TreeWithLeaves` for two
leaf sequences, `BeforeSort` for a sorted clone or `RowsByEnd` for paired
interval columns. Keep the actual wrapper call in the adapter. Preserve
method boundaries in optimized F# with `MethodImplOptions.NoInlining`.
State the domain of the prepared arrays, justify each assumption from the
original inputs and report the framework sorting contract where used.
Copies have their own storage. Frame the writable buffers of a loop with
`Prove.Modifies`. Keep the observed index in the calculation's read-only
`Prove.Invariant` expressions so every position sees the same certificate.
A skip leaves the connection to the public method open.

## Linked lists

For a [chain copied into an integer array](https://onurgumus.github.io/DotNetProve/reference/linked-structures.html#copying-chain-values),
assume `Acyclic` and a justified bound on `Prove.Nodes(head).LongCount()`.
Use `Prove.SameValues(head, nameof(Node.Data), Copy(head))` to check
the traversal order, duplicates and length. To check the public method
through the copy and the array calculation, use a checked projection.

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

For [levels, prefixes and common ancestors](https://onurgumus.github.io/DotNetProve/reference/linked-structures.html#levels-prefixes-and-common-ancestors),
use an optimized C# or F# spec with `IsTree` on two links and a justified
`TreeSize` limit. Compare the public result on a fresh stateless receiver.

- Use `RightmostValues` for one value per level. For `FirstMaximumLevel`
  require `NonemptyTreeValues` with a justified absolute bound. Test an
  all-negative tie. Both scans must freeze the queue width before adding children.
- Use `DownwardPathCount` for nonempty downward paths. Check that both
  child calls restore prefix counts. Try a zero root with two zero children
  and target zero. Five paths qualify. Report the stack space assumption.
- Use `DistinctTreeMembers` and `IsLowestCommonAncestor` only when both
  target objects belong to the tree and are distinct. Check identity on
  equal-valued nodes and when one target is the root.

For [path state](https://onurgumus.github.io/DotNetProve/reference/linked-structures.html#path-state-on-an-explicit-stack),
use `IsTree` and a justified upper bound on `TreeSize`. Compare the public
query on a fresh stateless receiver with `PathMaximumCount` for path
maxima including ties or `LongestAlternatingPath` for alternating edge
counts. Use a stack of value tuples (F# struct tuples). Check a tied
chain and a right edge followed by a left edge.

For [leaf order](https://onurgumus.github.io/DotNetProve/reference/linked-structures.html#leaf-order),
use `IsTree`, a justified bound on `TreeSize` and `SameLeafValues`.
Check that the stack pushes the right child first. Swap the pushes to
test that a pair of distinct leaves exposes the error.

For [binary tree height](https://onurgumus.github.io/DotNetProve/reference/linked-structures.html#binary-tree-height),
assume `IsTree` on the two links and a justified positive upper bound
on `Prove.TreeHeight(root)` that fits in Int32. Compare the recursive query
with that Int64 marker, widening the F# answer with `int64`. A null root
has height zero. A leaf has height one. Check a one-sided tree to catch a
missing child. Report the bound and the call stack assumption.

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
The side must be provably at most 46,340. A small-square retry can find
a bug but cannot establish the general claim.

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

### Graph reachability and shortest paths

For [graph traversals](https://onurgumus.github.io/DotNetProve/reference/arrays-and-spans.html#graph-traversals)
use an optimized C# or F# Boolean spec with a single domain assumption.
Compare the public call on a fresh stateless receiver directly with the query.
Choose limits from the real input contract and verify the shape in the guide.

- Pair `AdjacencyLists` with `ReachesAll` from zero, `UndirectedMatrix`
  with `ComponentCount`, or `OrientedTree` with `ReversalsToRoot` at zero.
- Pair `Maze` with `NearestBoundary` for the nearest exit excluding the entrance.
  For `SourceGrid` use independent rows and compare `CoverTime(grid)` on the
  left with the in-place spread on the right. Check final contents separately.
- Use `RatioNetwork` and `RatioAnswers` only for consistent exact stored ratios,
  with reciprocal edges, exact fraction products and one final rounding.

Inspect the verdict for each width. A missing direction or wrong pushed
vertex can cause a traversal skip. Report that as unresolved. Check a
deliberately wrong distance or counter for a concrete refutation.
