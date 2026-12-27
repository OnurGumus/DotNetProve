# Prover gaps

What should change in DotNetProve when a correct solution passes its tests
but the proof stops? Keep the smallest example that separates the working
part from the missing operation.

## From membership to a returned node

**Resolved in the checkout** · [700. Search in a Binary Search Tree](proof-steps.md#search-in-a-binary-search-tree)

A method that always returns the original root on a successful search
gets every yes-or-no question right. Search for 0 in a tree with root
−1 and right child 0. The caller needs the child. The
[regression test](../../tests/csharp/TreeLookups.cs) catches the wrong
object. A [read-only descent](../topics/binary-trees.md#searching-and-inserting-keys)
can now check both the returned key and absence on a null result.

## F# searches and conditional counts

**Resolved in the checkout** · [2095. Delete the Middle Node](proof-steps.md#delete-the-middle-node-of-a-linked-list)
and [215. Kth Largest Element](proof-steps.md#kth-largest-element-in-an-array)

For read-only list walks, compare the cursor with an element of the node
snapshot using `obj.ReferenceEquals`. The prover follows branch targets
even when the compiler put a `nop` there. For a conditional increment,
the two branches may rejoin just before the cursor advances. The prover
checks both paths against the count recurrence.

[Two failing variants](../../tests/fsharp/ScanIdentity.fs) illustrate why
the details matter. Picking the earlier middle fails on a two-node list.
Changing a strict threshold to an inclusive one fails on a single tie.

## String construction

**Resolved in the checkout** · [1768. Merge Strings Alternately](merge-strings-alternately.md#reproduce-the-result)

The initial check reached the last line of the solution, then stopped.

```text
ok   Buffer (nint 64): proved [1223 ms]
FAIL MergedString (nint 64): skipped: no IL body: System.String::.ctor(Char[])Void [441 ms]
```

The buffer and public result use the same character rule. The only extra
step is `new string(buffer)`. The constructor has no readable IL body in
this run, so the prover needed a rule for the framework operation.

The [new rule](../../src/DotNetProve/FrameworkText.cs) saves the memory
version that contains the array's current characters. For example, start
with a buffer containing `a` and `b`, make the string, then change the first
entry to `x`. The buffer now spells `"xb"` and the string still reads `"ab"`.
Null and empty arrays produce empty text. The rule also checks the string
length limit and accounts for allocations.

[Character assignment inference](merge-strings-alternately.md#infer-the-completed-prefix)
also removes the last explicit invariant from the solution. A read of
the constructed string gives the solver an index where it can apply the
buffer's prefix rule. Swapping the two input words at the call site
leaves the buffer check intact and fails the public result check on
two one-character words.

Both original checks now prove at 32 and 64 bits. The C# algorithm, specs
and input bounds stayed the same. Swapping the two input words in a temporary
copy failed the public check at both widths. A runtime test confirmed the
wrong answer for `"a"` and `"b"`.

[Constructor regression tests](../../tests/csharp/Strings.cs) · [Supported string operations](../reference/text-and-numbers.md#strings)

## Choosing between strings

**Resolved in the checkout** · [1071. Greatest Common Divisor of Strings](greatest-common-divisor-of-strings.md#reproduce-the-result)

The search can return a substring or the empty string. The earlier prover
could read each one separately. After the paths met, reading the result
stopped with `skipped: a string member on something not a string`.

```csharp
string result = take ? word.Substring(0, n) : "";
```

The [string rule](../../src/DotNetProve/FrameworkText.cs) uses the same
branch condition to select the length and the characters. Each side keeps
its own starting offset. Only immutable string storage qualifies. A mutable
span could change through another reference.

[Regression tests](../../tests/csharp/Strings.cs) cover the empty alternative,
two different substring offsets and a copied array that changes later.
`WrongBranch` fails when it expects the first branch's character on both
paths. Both `DividesBoth` and `Longest` now prove at both widths.

The [search inference](../../src/DotNetProve/TextSearch.cs) also handles
the two loops without proof parameters. A forward scan remembers that
every earlier comparison took the continuing branch. A descending
search tries the lower bound from the caller's comparison. When a
candidate length equals the current size, the two remainder checks
have the same operands as the ones in the proof. A first solver pass
can use just that equality. If it cannot prove a check, DotNetProve
retries with exact arithmetic.

Replaying several iterations exposed a second string issue. Two slices
of the same word could meet first and lose their string type. Joining
that result with the empty literal then lost access to its length.
The [three-way return test](../../tests/csharp/TextSearch.cs) checks both
the chosen character and the empty result.

## Reading a returned list

**Resolved in the checkout** · [1431. Kids With the Greatest Number of Candies](kids-with-the-greatest-number-of-candies.md#reproduce-the-result)

The public method returns a Boolean array through `IList<bool>`. The installed
0.1.22 prover skipped `EveryChild` at both widths when it reached the return
type. The smallest example needs just one write.

```csharp
var flags = new bool[1];
IList<bool> view = flags;
flags[0] = true;
return view.Count == 1 && view[0];
```

The [collection rule](../../src/DotNetProve/Program.cs) follows the original
array or exact list through the interface. The write is visible because both
names refer to the same object. An unknown implementation could run arbitrary
code in the indexer, so that case stays unsupported.

[Regression tests](../../tests/csharp/Lists.cs) also check the exception for
an invalid index and reject a claim that the view preserves the old value.
`EveryChild` now proves at both widths with the original return type.

## The left edge of a row

**Resolved in the checkout** · [605. Can Place Flowers](can-place-flowers.md#reproduce-the-result)

When `i` is zero, the previous index is `-1`. In the first version of
`Feasible`, the prover also checked the unsigned interpretation of
`i - 1` and reported a possible overflow. Unchecked subtraction has the
[same IL instruction for both interpretations](../topics/integer-overflow.md#signed-or-unsigned).

Writing `checked(i - 1)` makes the signed intent explicit. The installed
prover rejected that instruction in a loop invariant.

```text
skipped: loop annotations must come first and be read-only (Sub_ovf at IL_0074)
```

The [loop checker](../../src/DotNetProve/Loops.cs) now accepts checked
integer addition, subtraction and multiplication in explicit loop annotations
and conditions. The ordinary overflow checks still apply. For example,
`checked(i - 1u)` at unsigned zero must fail. The
[regression tests](../../tests/csharp/Loops.cs) cover that case, an overflow
on the second iteration, and a multiplication that overflows in the condition.

The [current proof](can-place-flowers.md#compute-the-capacity-independently)
uses two leading zeroes in a separate capacity table. The solution keeps
only the count and a Boolean for the last decision. The
[prefix analysis](../../src/DotNetProve/RollingPrefix.cs) checks whether
that Boolean agrees with a rise in the table. If the compiler drops an
unused decision, the prover can still check the count and replay a short
input from entry. Both flower proofs pass at both widths.

## Copying text in both directions

[345. Reverse Vowels of a String](reverse-vowels-of-a-string.md#reproduce-the-result)
starts with a mutable copy of the input. DotNetProve 0.1.22 skipped the call
to `System.String::ToCharArray()Char[]` at both widths.
[151. Reverse Words in a String](reverse-words-in-a-string.md#reproduce-the-result)
needs to return just the used part of an array. The same version skipped
`System.String::.ctor(Char[],Int32,Int32)Void` because the constructor
had no available IL body.

```csharp
char[] copy = "abcd".Substring(1, 2).ToCharArray();
string saved = new string(copy, 1, 1);
copy[1] = '!';
return saved == "c" && copy[0] == 'b';
```

Two offsets matter here. The substring starts at `b`, then the constructor
starts at `c` inside the copy. The [framework rules](../../src/DotNetProve/FrameworkText.cs)
reuse the span copy operation for the writable array and save the array's
memory version when building a string. Changing the array later preserves
the saved character.

[Regression tests](../../tests/csharp/Strings.cs) cover independent copies,
empty results, nulls, invalid ranges, and a length that could wrap when
added to the start index. See the [text reference](../reference/text-and-numbers.md#copying-a-character-array)
for the different null behavior of the two constructors. Both public results
now prove at both widths. Including the temporary final space in Reverse Words
refuted its length claim at both widths.

## Reversing selected characters

[Reverse Vowels](reverse-vowels-of-a-string.md#match-occurrences-from-opposite-ends)
previously needed a proof-only table of source positions. Two ordinary
`CountAny` calls now identify an occurrence using the original text.
The installed 0.1.22 tool followed the library implementation into
`RuntimeHelpers.IsBitwiseEquatable` and reported an exception at both widths.

The checkout [counts matches](../../src/DotNetProve/CharacterCounts.cs)
against a literal character set. Its [loop analysis](../../src/DotNetProve/FilteredReversal.cs)
checks the two cursors and both writes against those counts. The
[regression tests](../../tests/csharp/CharacterCounts.cs) reverse punctuation
and catch a lost character on `"?#"`. The proof uses the full input bounds.
Only the search for a concrete failure tries a two-character input.

## Span temporaries in loops

**Resolved in the checkout** · [151. Reverse Words in a String](reverse-words-in-a-string.md#scan-left-copy-forward)

The first version needed a `CopyWord` helper to prove this line inside the loop.

```csharp
s.AsSpan(i, length).CopyTo(buffer.AsSpan(written));
```

The compiler saves the source span in a hidden local and takes its address
to call `CopyTo`. Could that local still hold the previous word? Here the
assignment and the address load are consecutive instructions. Every path
to the call creates the span for the current word first.

The prover now checks [each use of the local](../topics/loops.md#span-temporaries)
before treating it as temporary. Reverse Words proves directly at both
widths. [Regression tests](../../tests/csharp/SpanMembers.cs)
also check that a short destination and a write outside the declared range
still fail. A branch that can bypass the assignment or a read of the last
span after the loop still leaves the proof open.

The first inline version still took a suffix-size table and four proof
indices. The proof now chooses just one non-space position. Two string
searches find its word and a [forward counting loop](../topics/loops.md#copying-words-in-reverse-order)
computes the output offset. The [loop analysis](../../src/DotNetProve/WordScans.cs)
derives the relation between the pending fragment and the written prefix.
It checks the offset arithmetic and the copied character separately.
Changing the final length from `written - 1` to `written` still produces a
counterexample at both widths.

## In-place run encoding

**Resolved in the checkout** · [443. String Compression](string-compression.md#check-where-one-run-meets-the-next)

The first proof added a snapshot and an array of output offsets to the
solution. That made the solution responsible for reporting where to
check its own writes. Now a read-only scan counts the output slots
before compression starts.

[Run inference](../../src/DotNetProve/RunScans.cs) relates both scans
to the same input boundaries. A run of twelve characters illustrates
why the writer needs two cursors. Its first eleven characters advance
the reader without advancing the writer. Only the twelfth adds the
three slots for the symbol and its two digits. The prover checks the
width rule, the original contents of the unread suffix and the character
at an arbitrary position in the chosen run. The [tests](../../tests/csharp/RunScans.cs)
include a writer that gets the length right but emits the wrong marker.

## Products inside loops

**Resolved in the checkout** · [238. Product of Array Except Self](product-of-array-except-self.md#reproduce-the-result)

The first proof asked the solver about all the prefix products, suffix products
and output bounds in one query. That version ran out of time. Splitting the
proof into the choice of factors and the exactness of one multiplication
helped isolate a second problem. The solver was still expanding multiplications
even when both sides had exactly the same operands.

The [prover](../../src/DotNetProve/ProductFacts.cs) can now try a weaker check for
loops. It gives symbolic products of each width a common function. Equal
inputs produce equal results. For example, if `a == b`, then `f(a, x) == f(b, x)`.
This is enough to follow a product through an array write and a later read.

Why is this safe? Ordinary multiplication is one of the possible functions.
If no function can violate the claim, multiplication cannot violate it either.
If the solver finds a possible violation or cannot decide, DotNetProve retries
with exact bit-vector multiplication. Only the exact check can produce a
counterexample. The [loop regressions](../../tests/csharp/Loops.cs) include
a case requiring `3 * 5 == 15` and a checked multiplication that must overflow.

The [running product inference](../../src/DotNetProve/ProductScans.cs)
also lets the proof use ordinary C# loops in place of two trace arrays.
Each unchanged input has a prefix product and a suffix product at every
boundary. An empty range gives one. At an arbitrary iteration, the solver
only needs the equation for extending that range by one factor.
Both the reference loop and the implementation must preserve this rule.
The [regression tests](../../tests/csharp/ProductScans.cs) include a write
between scans that changes the expected product.

The separate arithmetic lemma uses [Math.BigMul](../topics/integer-overflow.md#full-width-products).
DotNetProve now handles 32-bit signed and unsigned factors directly, including
in loop invariants. Changing the first pass to include the current factor
broke `EveryProduct` at both widths. The arithmetic lemma still passed.

## Comparing areas

**Resolved in the checkout** · [11. Container With Most Water](container-with-most-water.md#why-the-shorter-wall-can-go)

When we discard a wall, we compare two products whose factors can all
differ. Knowing what happens for equal factors is insufficient. The old
check left six questions about overflow, invariants and the result open
with a one-second limit per solver query. The installed 0.1.22 tool also
ran out of a 35-second total budget. Use the checkout to reproduce the proof.

The width needs at most 17 bits and the depth at most 14. Their product
is strictly below `2^31`. The [solver rules](../../src/DotNetProve/ProductFacts.cs)
try all splits of 31 bits between two nonnegative `int` factors. This is a
sufficient test for fit. The ordinary arithmetic check handles other cases.

For `0 <= x <= u` and `0 <= y <= v`, we can conclude `x * y <= u * v` if
both products fit. The prover uses the signed multiplication checks from
`[NoOverflow]` to guard this comparison. The weaker solver pass still
accepts only proofs. Any other outcome goes back to exact arithmetic.

Two [regressions](../../tests/csharp/Loops.cs) show why these guards matter.
Multiplying 3 and 4 by −2 reverses their order. Multiplying 32,768 by
65,536 wraps to `int.MinValue`, below the product obtained with 32,767.
The prover reports both the overflow and the false comparison.

The original proof passed two competing indices and a two-slot winner
array into the solution. The proof now compares the one-argument
method with [two ordinary nested loops](../topics/loops.md#maximum-score-over-pairs).
The prover checks that the reference visits the winning pair and that
the two-pointer scan reaches the same maximum. If induction
is inconclusive, a retry can evaluate every pair on two or three walls.
Reversing the comparison and adding one to each improvement both produced
false returns at 32 and 64 bits. A short retry can only disprove a claim.

## Finding an input for a dictionary loop

**Resolved in the checkout** · [1679. Max Number of K-Sum Pairs](max-number-of-k-sum-pairs.md#reproduce-the-result)

After checking the pairing rule, the prover still needed to show that
an input could satisfy the assumptions. This separate [vacuity check](../topics/spec-strength.md#checking-for-vacuous-proofs)
could stall when the solver tried to construct a whole array satisfying
a quantified predicate. Even a single entry could answer the question.

For quantified loops over numeric dictionaries, the [diagnostic](../../src/DotNetProve/Vacuity.cs)
can now try input arrays of length at most four first. It accepts only
a real witness that satisfies the original predicates. If that attempt
fails, the full search still runs. The [LongerThanSample regression](../../tests/csharp/Loops.cs)
requires exactly five entries and proves at both widths. The pairing
proof itself still covers up to 100,000 entries.

## Counting partners without a trace

The old pairing solution needed two observer indices and three proof-only
arrays. The [new proof](max-number-of-k-sum-pairs.md#connect-the-scan-to-the-proof)
uses `nums.AsSpan(0, i).Count(value)` inside a read-only helper. The
prover now follows static helpers called by a range predicate and can
introduce a prefix frequency function at its first use in that predicate.
The input bounds must also hold at the index used to check arithmetic
inside the helper.

The [dictionary analysis](../../src/DotNetProve/MatchingScan.cs)
checks how many unmatched copies remain for an arbitrary key. The
[regression tests](../../tests/csharp/MatchingScan.cs) cover XOR partners,
a reused occurrence, and a helper that writes to the input. The checker
still rejects the writing helper. Replaying up to three arrivals can
show a pair consuming an occurrence twice.

## Comparing averages

**Resolved in the checkout** · [643. Maximum Average Subarray I](maximum-average-subarray-i.md#reproduce-the-result)

The installed 0.1.22 tool left two checks open at both widths with a
three-second limit per solver query. One concerned a recorded window sum.
The other compared the public `double` result with the mean of the winning
window. The spec already knew that both integer sums were equal.

The [floating-point model](../../src/DotNetProve/FloatingPoint.cs) now
remembers when a `double` quotient came from two signed 32-bit integers.
When both quotients share the same nonzero divisor `d`, equality of the
rounded results is equivalent to equality of the numerators. Distinct
fractions differ by at least 1/|d|. Each quotient has magnitude at most
2³¹/|d|. Even allowing for rounding on both sides, the error is too small
to close the gap.

For a zero divisor, infinities with the same sign compare equal and
`0.0 / 0` yields NaN. Different divisors still use IEEE comparison.
For example, `1.0 / 3` and `2.0 / 6` compare equal. See the
[numeric regressions](../../tests/csharp/Numbers.cs).

The [integer window rule](../topics/loops.md#summing-integer-windows)
now checks a rolling sum for every legal width. This removes the sum
table, winner and two observation indices from the solution. Initializing
the best sum to zero produced a concrete counterexample at both widths.

## Integer absolute value in loops

**Resolved in the checkout** · [1732. Find the Highest Altitude](find-the-highest-altitude.md)

An earlier proof bounded the distance from zero after each leg with
`Math.Abs((long)altitude) <= 100 * i`. Before the loop checker changed,
both widths stopped at the call, even though ordinary code could already
use integer absolute value.

```text
FAIL HighestPoint (nint 64): skipped: loop annotations must come first and be read-only (Call at IL_0022)
```

The [loop checker](../../src/DotNetProve/Loops.cs) now accepts the framework
`int` and `long` overloads in annotations and conditions. The usual call
checks still run. The magnitude of `int.MinValue` is 2,147,483,648, one
more than `int.MaxValue`. The [regression tests](../../tests/csharp/Loops.cs)
check that this call still reports overflow and that a loop can use
absolute value in its invariant, condition and decreasing measure.

The current spec uses the maximum of a separate table of
[signed prefix sums](../topics/loops.md#signed-prefix-sums).
The [inference code](../../src/DotNetProve/PrefixSums.cs) proposes a
growth bound and checks it against the actual addition. If that bound
fails, a short run from entry can reveal an overflow. The
[regression test](../../tests/csharp/RollingPrefix.cs) supplies
`[int.MaxValue, 1]` with only a lower bound on each item. Both widths
report the second addition overflowing.

## Finding a missed first pivot

**Resolved for this example** · [724. Find Pivot Index](find-pivot-index.md#try-a-mistake)

With `if (left == right && i != 0)`, the loop can skip a balanced
candidate. The original search returned `unknown` at both widths even
with a 20-second query timeout. Specifying `[0, 0]` and candidate zero
exposed the broken invariant. Could the prover find a failure by itself?

The [solver retry](../../src/DotNetProve/Program.cs) now tries a fixed
length of one when a quantified loop check with a single input array
remains inconclusive. A fixed length lets the solver substitute a known
value for the array boundary. The retry retains the original assumptions
and accepts only a counterexample. If length one is illegal or reveals
no mistake, the check stays open.

The current spec checks every earlier index with `Contract.ForAll`.
The [inferred loop check](../../src/DotNetProve/LoopInference.cs)
can replay the scan from entry when a proposed invariant fails.
At both widths the altered method now produces a false return from
the spec. The [runtime check](../../examples/algorithms/PivotIndex/check-mistake.py)
also runs the changed method on `[0]` and `[0, 0]` to demonstrate both
a missed pivot and a later tie.

## Repeated loop annotations

**Resolved for common C# loops in the checkout** · [Kids With Candies](kids-with-the-greatest-number-of-candies.md#infer-a-correct-prefix) · [House Robber](house-robber.md#check-the-loop)

Earlier versions of these walkthroughs repeated the same two lines in
almost every forward scan.

```csharp
Prove.Invariant(0 <= i && i <= nums.Length);
Prove.Decreases(nums.Length - i);
```

For a [zero-based counted loop](../topics/loops.md#counted-loops), the
prover now reads the operands of the compiled test and proposes those
facts when the programmer supplies an invariant without a measure.
The [induction step](../../src/DotNetProve/Loops.cs) still checks what
the body actually does. A [test that decrements the index](../../tests/csharp/Loops.cs)
before the normal increment fails because no progress was made.

For a [simple array assignment](../../src/DotNetProve/ArrayMap.cs), the
prover can also derive what every earlier slot contains. Kids With Candies
now uses ordinary C# throughout the solution. Changing the comparison
from `>=` to `>` still breaks the independent specification at both widths.

The [backward reconstruction in House Robber](house-robber.md#find-a-legal-winner)
uses a second pattern. For a local `int` guarded by `left > 0`, the
prover tries `left` as the measure and its entry value as an upper bound.
Both one-step and two-step moves must make progress. The
[countdown tests](../../tests/csharp/Loops.cs) catch a stalled branch and
disprove a claim that a two-step loop always stops exactly at zero.

In [Is Subsequence](is-subsequence.md), the first proof passed two
position arrays and an observer into the scan. The spec now builds a
[Boolean table of reachable prefixes](../topics/loops.md#ordered-matches)
in ordinary C#. The prover checks how the descending loop updates that
table and how the greedy counter tracks its last true entry. The same
[prefix step](../../src/DotNetProve/LoopInference.cs) also handles counting
occurrences and tracking survivors in Move Zeroes.

## Returning two lists

**Resolved for fixed outer indices in the checkout** · [Find the Difference of Two Arrays](find-the-difference-of-two-arrays.md)

Both widths originally stopped when creating the outer array.

```text
skipped: the size of System.Collections.Generic.IList`1<Int32>
```

The [array model](../../src/DotNetProve/ListArrays.cs) now tracks which
list or array each outer slot refers to. A write to the inner array is
visible through the row. Replacing the row leaves an earlier reference
pointing to the original array. The [tests](../../tests/csharp/Lists.cs)
cover both operations, a bad index and a swapped result. Selecting an
outer slot with a symbolic index remains unsupported.

Previously the example also recorded a position for each observed value.
The [presence table rules](../topics/loops.md#presence-tables) now infer
which values the scan emits. The proof checks membership and increasing
order directly on each returned row. The [predicate tests](../../tests/array-limits/FlagScans.cs)
cover reads on known arrays, writes and unknown implementations.

## Reading a square integer grid

**Resolved for read-only cells in the checkout** · [Equal Row and Column Pairs](equal-row-and-column-pairs.md)

The installed prover skipped both widths with `a value of type Int32[][]`.
The binary grid traversal rule can count connected components, but a row
comparison needs the actual value at an arbitrary pair of indices.

The [integer grid model](../../src/DotNetProve/IntegerGrid.cs) gives
each row its own length and null check. A `Contract.ForAll` in the spec
states what makes the input square. Both indices must be safe for every
read. The model permits equal rows and repeated row references. Mutation
and row identity remain [outside its scope](../reference/arrays-and-spans.md#read-only-square-grids).

The first proof passed two indices, a Boolean and a trace array through
the solution. A [C# reference sum](../reference/arrays-and-spans.md#count-ordered-pairs)
now computes the expected count in the spec. The [inference code](../../src/DotNetProve/SquareScans.cs)
checks how both loops update the number of matches seen so far.
The solution has the same signature in both builds.

Changing the column read to a second row read breaks the proof at both
widths. On `[[1,2],[3,4]]` the faulty method reports two matches instead
of zero. [Regression checks](../../tests/csharp/GridComponents.cs) also
reject the claim that every square matrix is symmetric.

## Counting without trace arrays

**Resolved for the two counting patterns in the checkout** · [Close Strings](determine-if-two-strings-are-close.md) · [Unique Number of Occurrences](unique-number-of-occurrences.md)

The first versions passed an arbitrary slot and step into the implementation
and saved running counts in proof-only arrays. That made a single increment
hard to find. The [frequency rules](../topics/loops.md#frequency-tables)
now connect a single pass over the input to a C# reference loop that
calls `AsSpan().Count` for each possible value. Both examples use the same solution source in both builds.

The [loop analysis](../../src/DotNetProve/FrequencyLoops.cs) checks the
update for an arbitrary slot. It also checks comparisons of frequency
groups and the inverse relationship between a count and its first owner.
These rules cover specific optimized loops. They do not infer the problem's
decision rule or the mathematical argument about legal letter swaps.

A symbolic count alone may describe an unreachable state. When a check
fails, a short retry can evaluate counts directly on inputs of at most
two elements. A confirmed example refutes the claim. An unsuccessful
retry leaves the original check open. Changing the length check in Close
Strings produced unequal words at both widths. Shifting the integer table
one slot too far produced an out-of-range access for `[1000]`.

## A rolling count with a caller-supplied width

**Resolved for character counts in the checkout** · [Max Vowels](maximum-number-of-vowels-in-a-substring-of-given-length.md)

The first proof wrote a running count at every boundary and recorded a
winning window. It passed four extra arguments into the solution. The
existing integer window rule expands a small constant number of terms,
which cannot cover every legal width up to 100,000.

[Windows, Count and Max](../topics/loops.md#counting-characters-in-a-window)
let the spec name the set of characters and the width directly. The
[loop analysis](../../src/DotNetProve/RollingWindows.cs) checks how the
implementation extends a suffix and updates the maximum. The spec
defines membership independently, so a typo in the solution's character
test can fail the proof. Changing the first departure from `i >= k` to
`i > k` produced a two-character counterexample at both widths.

## Keeping the order of repeated values

**Resolved for a two-cursor integer scan in the checkout** · [Move Zeroes](move-zeroes.md)

The first solution carried a proof-only rank array, an observer and six
invariants. Counting zeroes in a [prefix](../topics/loops.md#stable-in-place-compaction)
with `nums.AsSpan(0, k).Count(0)` gives the spec a way to determine a
destination from the original array. This matters when moving a value changes the number of
zeroes before its original position.

The [regression tests](../../tests/csharp/Frequencies.cs) use an arbitrary
integer as the value to skip. They also catch two different mistakes.
Clearing a source that equals its destination loses the only value in
`[7]`. Leaving the old slot untouched after a move turns `[0, 7]` into
`[7, 7]`. The second mistake preserves the packed prefix and violates
the suffix check.

## Counterexamples and solver limits

Deliberate mistakes help distinguish a missing proof from an actual bug.
Here are some experiments where some solver queries returned `unknown` even
though the release code demonstrated the bug.

| Change in a temporary copy | What happened |
| --- | --- |
| Start the maximum sum at zero | `BestMean` rejected the initial invariant and left another check inconclusive. With `[-3, -2]` and width 1 the faulty result was zero and both widths rejected the initial invariant. |
| Shrink a binary window as soon as it uses its entire budget | Earlier checks needed a supplied prefix table. The [slice count proof](max-consecutive-ones-iii.md#try-a-mistake) now finds a false return at both widths by replaying the loop with exact counts on short inputs. |
| Return a one-character prefix for every successful string search | Earlier runs left some queries inconclusive. After the [string fixes](#choosing-between-strings), replaying the search from entry found two-character counterexamples to both claims at both widths, without supplying [specific input pairs](greatest-common-divisor-of-strings.md#try-a-mistake). |
| Ignore the flower just added on the left | The earlier check was inconclusive for `Unbeatable`. Now `FitsExactly` finds a false return at both widths for three empty plots and a request for three flowers. |
| Leave the right vowel in place | The old search was inconclusive at 32 bits. The [counting proof](#reversing-selected-characters) now finds a false return at both widths. On `"aE"` the broken method returns `"EE"`. |
| Require strictly more space than requested | Replaying the final comparison found one-plot counterexamples at both widths. The broken method rejects both zero additions to `[1]` and one addition to `[0]`. |

The restricted inputs above reproduce failures only. The successful proofs
of the original solutions use the full problem bounds.

## A proof that needed more information

In [House Robber](house-robber.md#check-the-loop), an earlier solution
took a second array in the proof build. Each iteration recorded the best
payout there. The spec now builds its own table. The
[rolling prefix inference](../../src/DotNetProve/RollingPrefix.cs)
connects consecutive entries to the implementation's two locals. The
[regressions](../../tests/csharp/RollingPrefix.cs) use addition and
alternating XOR to exercise the same rule independently of the puzzle.

Two later loops use that table to compare payouts and reconstruct a
legal selection. They formerly needed an explicit empty write range.

```csharp
Prove.Modifies(totals, 0, 0);
```

The [write analysis](../../src/DotNetProve/FieldWrites.cs) now recognizes
array lengths and primitive element reads in a loop body. A read can
change what the loop computes while leaving the table intact. Both
loops therefore keep the earlier entries without that annotation.
The method-level `Prove.Modifies(nums, 0, 0)` still checks the separate
promise to leave the input unchanged.

[Adding the current house to the wrong total](house-robber.md#try-a-mistake)
breaks the comparison at both widths. The replay checks a real input
from entry, since a failed invariant alone could also mean that the
prover chose the wrong relationship between locals and slots.

## Reference tables for rolling rows

[Unique Paths](proof-steps.md#unique-paths), [Edit Distance](proof-steps.md#edit-distance)
and [Longest Common Subsequence](proof-steps.md#longest-common-subsequence)
keep one row at runtime. A proof-only array specifies all the rows. A
power-of-two stride lets the solver determine a column from the low
bits of an index. The recurrence never reads padding.

At a scalar update, the solver first tries instances of the quantified
predicates at the actual array indices. A check inside a predicate can
also use its own index. These trials can only discharge an obligation
when the weakened assumptions still rule out a counterexample. For the
separate check that the assumptions admit an input, small dimensions
can produce a witness even when a padded table needs thousands of slots.
The witness must satisfy the original predicates.

## Comparing rates and products

In [Koko Eating Bananas](proof-steps.md#koko-eating-bananas), the same
nonnegative dividend occurs with two positive divisors. Increasing the
divisor cannot increase the quotient. The solver can try an abstract
quotient with this order and range before expanding the division into
bits. Halving the search interval stays exact.

In [Successful Pairs](proof-steps.md#successful-pairs-of-spells-and-potions),
two signed 32-bit inputs widened to 64 bits have a product of magnitude at
most 2^62. An abstract product can use that fact and compare products of
ordered nonnegative factors when both products fit. Both arithmetic
trials accept only an unsatisfiable counterexample query. A reported
failure needs the original arithmetic.

## Checking the traversal that calls a helper

**Resolved in the checkout** · [Graphs](proof-steps.md#graphs) and [grid searches](proof-steps.md#grid-searches)

In [Keys and Rooms](proof-steps.md#keys-and-rooms), room zero holds the key
to room one. The correct update marks room one and schedules it. Pushing the
index of the key instead would schedule room zero again. A check of the mark
and the counter alone cannot see that difference. Add room two behind room
one and the broken traversal misses it.

The [graph reader](../../src/DotNetProve/GraphTraversal.cs) follows the
compiled loops, including which vertex enters the worklist. It requires a
complete scan at each pop. The [induction](../../src/DotNetProve/GraphProof.cs)
checks closure at exhaustion and accounts for the remaining rooms. The
[distance checks](../../src/DotNetProve/DistanceProof.cs) also need FIFO
order, so a new discovery takes its shortest distance from the current layer.

Try two edits separately with the [mutation runner](../../examples/algorithms/check-steps.py).
Decrementing the remaining count twice gives a concrete false answer on
the two-room example. Pushing the index breaks the supported traversal shape.
The checker leaves that second result unresolved. Both outcomes prevent a
false proof, and only the first supplies a counterexample.

## Record the next case

1. Pick an entry in the [study plan](study-plan.md). Link the original problem,
   state its input bounds and describe the observable result in your own words.
2. Keep a C# implementation, independent runtime tests and a named spec.
   Use XML comments to explain the contract and a small example to explain
   the hardest step. [Reverse Linked List](reverse-linked-list.md) is a short model.
3. Run the release tests and the proof build. Record each method's verdict at
   both widths. Save the command, tool revision and the first diagnostic.
4. If a check fails, try the reported input in the release build.
   A failure marked `under invariant` may describe an unreachable state.
   A timeout or skip leaves the claim open. [Read a proof report](../reference/reports.md).
5. Keep the original spec and one deliberately incorrect implementation for
   comparison. After a prover change, check both with the same bounds and
   budget. Keep the earlier result so readers can see what changed.

The [algorithm validation experiments](../../examples/algorithms/Validation/README.md)
show how to preserve a failing case and rerun it after improving the prover.
