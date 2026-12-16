# Proving parts of DotNetProve

Run `tests/run.sh --self` with Z3 on PATH. The normal tool reads a separate Release
build with `SelfProof=true`, which enables contracts and loop annotations on the
[production helpers](../src/DotNetProve/SelfProof.props) shared with the runtime checks. The
[expected report](../tests/self.expected) covers 500 production methods and
five proof-only references at both native widths. The [coverage check](../tests/self-coverage.py)
counts each full signature once and requires a proved verdict at 32 and 64
bits. It checks that all five references are present and that each dependency
is proved at the same width. A skipped, bounded, missing or duplicate
result fails the check. The [runtime checks](../tests/self/Program.cs)
compile the same production helpers without the annotations.

These are local guarantees under the stated preconditions. They depend on the IL
interpreter, its models and Z3. They do not establish that the whole prover is
sound or that all its callers satisfy the preconditions.

## How far do contracts reach?

A proof must establish the preconditions of the calls it reaches. It can
then use the callee's postconditions. For example,
[`Capacity`](../src/DotNetProve/TableRules.cs) must establish a nonnegative
width for both `EntryBits` and `ConstantBits.Mask`. The report names both
dependencies. Proving `Capacity` does not automatically start a proof of
`ConstrainTableCounts` in [Collections.cs](../src/DotNetProve/Collections.cs).
The latter belongs to the full engine and is outside the self-proof build.

The [call chain test](../tests/usage/callers/CallChain.cs) starts with
`--only Root`. The prover follows `Root` to `Bridge` and then through the
unannotated `Inline` wrapper to `Leaf`. At 32 bits, `Leaf(0)` breaks its
postcondition and both callers report `dependency_unproved`. At 64 bits,
all three methods prove. The wrapper has no separate verdict. Passing
`-1` through it breaks the precondition at the call inside `Inline`
at both widths. The test checks both width orders and every dependency.

## Testing both callers and the prover

The current snapshot names callee contracts in 180 of the 500 production
proofs. For example, [`SuccessorCandidates`](../src/DotNetProve/WorkerRules.cs)
must show that the selected worker is runnable and awake before calling
`SleepCandidates`. [`LocalOperandSize`](../src/DotNetProve/DecodeRules.cs)
must exclude a switch before asking for a fixed operand size.

Two callers exposed a gap in the storage contracts.
[`ReferenceBytes`](../src/DotNetProve/StorageLayout.cs) and
[`Size`](../src/DotNetProve/ScalarLayout.cs) need an exact byte count.
With 32-bit multiplication, both 4 and 536,870,916 satisfy
`bytes * 8 == 32` after wrapping. Both implementations returned the right
size, but their postconditions allowed either answer. Using `8L` in
[`StorageLimits`](../src/DotNetProve/StorageLimits.cs) and
[`PrimitiveRules`](../src/DotNetProve/PrimitiveRules.cs) proved both callers.
Restoring only the old postconditions refuted both callers at both widths.

`tests/run.sh --usage` also evaluates explicit `Requires` expressions in the
running CLI, including calls from methods outside the self-proof assembly.
The test-only [recorder](../tests/usage/CallerChecks.cs) reports each reached
expression once and saves a stack trace on failure. The [invoice test](../tests/usage/invoice/Invoice.cs)
forces a retry outside the solver's small decimal sample, then reopens the
cache. The [solver tests](../tests/solver.sh) force an isolated retry with
the remaining time budget. In the 500-method build the suite reached all
288 explicit preconditions without a violation. Each site identifies a file
and line, and several callers can reach it. This checks the executed inputs
only. It cannot establish that every call satisfies the contract.

The [runtime comparisons](../tests/self/CompositionChecks.cs) cover all pairs
of signed bytes, all worker and sleep masks for four workers, shift boundaries
and switch offsets. The [end-to-end check](../tests/usage/compare.py) runs
40 closed C# claims on .NET and compares each result with the 32-bit and
64-bit proofs. It caught a skipped pointer round-trip when `conv.u` discarded
the symbolic location of a stack slot. The interpreter now keeps that
location for [supported accesses](support.md#stack-addresses). Two separate
checks require a skip for numeric address use and for passing the pointer
to another method. Neither skip contributes to the proof count.

[Caller tests](../tests/self/CallerTests.cs) check storage limits against
`BigInteger` and round-trip every UTF-16 code unit. In the self-proof build,
[`DivideWords`](../src/DotNetProve/WordOperations.cs) and
[`ArrayLimit`](../src/DotNetProve/StorageLayout.cs) also assert the exact
arithmetic on local operands. Those assertions check the implementations.
Only the postconditions are available to callers.

The [width tests](../tests/usage/oracle/WidthChecks.cs) exercise discovery
in both width orders. Discovery used to stop when it could no longer suggest
a common edit, or let the last width decide whether the body was safe. It
now checks each width even after rejecting the edit. The tests require the
zero divisor at the failing width and no guard on the already safe method.

The [failure reason tests](../tests/usage/oracle/Reasons.cs) check the
verdict and the expected outcome separately. A trailing separator used to
make `[ProveFails("overflows|")]` accept a false return. The
[matching rule](../src/DotNetProve/ResultPolicy.cs) now requires a nonempty
alternative for each problem, including when two problems occur in one method.
The checker reads the constructor signature to distinguish an omitted
reason from an explicit empty string. A parameterless attribute can still
have named arguments.

[WaitGraph](../src/DotNetProve/WaitGraph.cs) follows monitor owners.
With at most four workers, a chain that survives four edges must repeat.
The proof checks that a reported worker lies on a cycle. The
[independent traversal](../tests/self/EngineChecks.cs) checks the first
repeated worker from every start in all 698 graphs of two to four workers,
including self-edges. A reentrant monitor acquisition never creates such
an edge in the scheduler.

In temporary copies of the 500-method build, we changed one method at a
time. All 43 injected faults were refuted at both widths. Sixteen broke a
callee precondition, including swapping the spent and total retry budgets,
misreading a short branch displacement and deferring an invalid worker.

In a temporary copy of the 400-method build, all 30 injected faults were
refuted at both widths. Seven broke callee preconditions, including a
swapped divisor, an invalid worker index and a shortened sign-extension
width.

In an earlier build, 25 deliberately faulty implementations were refuted
at both widths. Three failed a callee's precondition. They let a sleeping
worker run, passed a switch to the fixed-size decoder, or swapped the
time budget and elapsed time in a solver retry. Other faults included
ignoring a solver protocol error and interpreting an unknown answer as
proof that a state was unreachable.

## Interpreter and metadata checks

- [InstructionSemantics](../src/DotNetProve/InstructionSemantics.cs) and
  [InstructionEffects](../src/DotNetProve/InstructionEffects.cs) compare
  opcode names against CLI encodings, including short and long branches.
- [ControlFlow](../src/DotNetProve/ControlFlow.cs) checks branch boundaries
  in contracts and loops. The backwards scan for an `OldValue` operand
  accumulates stack depth in 64 bits.
- [SymbolicRules](../src/DotNetProve/SymbolicRules.cs) checks Boolean folding,
  narrowing, reference comparisons and pointer arithmetic.
  [NumericModel](../src/DotNetProve/NumericModel.cs) covers floating-point
  operations, quiet NaNs, decimal scales and memory writes.
- [InitializerRules](../src/DotNetProve/InitializerRules.cs) checks metadata,
  section bounds and progress of the balanced byte lookup.
  [TableRules](../src/DotNetProve/TableRules.cs) checks key capacity and
  whether operations have enough arguments to read a value or out location.
- [PrimitiveRules](../src/DotNetProve/PrimitiveRules.cs) checks storage and
  stack widths. [CandidateRules](../src/DotNetProve/CandidateRules.cs) checks
  inference, discovery and comparison eligibility.

[Runtime checks](../tests/self/SemanticsChecks.cs) compare branch encodings
against Reflection.Emit, exercise three-valued Boolean logic and check every
binary16 bit pattern. In a temporary copy we introduced 20 faults across the
new helpers. All 20 were refuted at both widths. Dropping the out argument
check admitted a one-argument `TryGetValue`. Removing signed remainder from
the division guard failed for opcode `0x5d`.

## Which results can support a proof?

[SolverRules](../src/DotNetProve/SolverRules.cs) checks when a response can
settle an obligation, witness reachability or enter the cache. A batch needs
one answer per requested ID in order and a clean solver run. A proof cache hit
requires unanimous `unsat`. Reachability requires unanimous `sat` for reuse.
An `unknown` answer can trigger a retry but cannot settle either question.

[Protocol tests](../tests/solver.sh) exercise the reader and cache together.
A test solver could previously make a false method pass by printing `unsat`
followed by an indented error, a conflicting answer or an unexpected ID.
The same happened on an unexplained exit code of 1. The tests submit each
bad response twice and check that the second request reaches the solver.
Z3 can legitimately return 1 for a request for a model after `unsat`. The
reader checks the diagnostic and the question it follows.

[ProofRules](../src/DotNetProve/ProofRules.cs) checks when to retain an
obligation, how body checks propagate and when a dependency invalidates a
caller. A result bounded by length cannot justify an unrestricted call.
A negative `Prove.UpTo` bound used to exclude every array, even proving
a method that always returned false. The [boundary cases](../tests/broken/LengthBounds.cs)
now require a skip for a negative bound and a counterexample at length zero.

In temporary builds we changed 18 decisions across the solver, proof rules,
arithmetic, storage, IL and scheduler. Each changed method was refuted at
both widths. For example, allowing a worker to treat a field write as a local
operation failed at opcode `0x7d` (`stfld`). Replacing the left shift count
guard with a strict greater-than test failed at a width and count of 64.

## How can a test catch a false proof?

Imagine a fold that returns its accumulator unchanged at every step. Give
it a record with `Count = 42` from the head of a list. After nine steps,
what should the count be?

An earlier model read a placeholder zero when converting this record into
the initial state for induction. It could prove `result.Count = 0`.
Running the compiled function immediately exposes the error. Nine items
matter because a short fold can run step by step and miss the faulty
conversion in the inductive proof.

The full `tests/run.sh` suite checks the model from three directions.

| Check | What it catches |
| --- | --- |
| [Prove field preservation](../tests/fsharp/FilterChecks.fs) for arbitrary initial fields and list lengths | Losing the seed, swapping fields or rejecting a valid fold |
| Check the deliberately false zero claim with `ProveFails` | Accepting a false theorem. The current induction engine reports this claim as inconclusive because an abstract final state alone supplies no concrete execution. |
| [Run the compiled specs](../tests/fsharp/RecordRuntime.fsx) with concrete inputs | A disagreement with F# semantics, including at lengths eight and nine |

Replay provides another independent check when a concrete input exists.
For example, two records can both display the name `"Ada"` while holding
different string objects. The [identity tests](../tests/broken-fsharp/ListExample.fs)
check that the original spec fails again in the worker for both shared and
distinct references. Replay alone cannot detect a false proof because a
successful proof supplies no counterexample to replay.

## Contract inference

The full `tests/run.sh` suite also compiles the production helpers with checked
arithmetic and their contract calls omitted. At both native widths, [inference](specs.md#inferring-contracts)
finds that `ComparisonBits` needs both arguments below `int.MaxValue` and
returns at least as much as either argument. For `Milliseconds`, the positive
branch already caps large timeouts. The solver finds the lower bound
`seconds >= -2147483` for safe multiplication. We keep the stronger
`seconds >= 0` in the source because a negative timeout is invalid.

## Determinism

Six helpers carry [`Deterministic`](specs.md#checking-determinism) in the
self-proof build. DotNetProve checks `Mask`, `SignExtend`, `CanFoldSignedDivision`,
`ArithmeticBits`, `ComparisonBits` and `Milliseconds` at both native widths.

In a temporary copy of [`Milliseconds`](../src/DotNetProve/SolverTimeout.cs),
we replaced its exact result contract with a weaker nonnegative bound and
let a mutable flag round zero seconds up to one millisecond. The two-call
check caught the change at both widths. For the same input of zero seconds,
one call returned 1 and the other returned 0.

## Equivalence

The self-proof build compares three [constant-folding helpers](../src/DotNetProve/ConstantBits.cs)
with reference functions at both native widths. The references exist only in that build.

| Helper | Reference calculation |
| --- | --- |
| `Mask` | Shift an all-ones word right to keep the low bits. |
| `SignExtend` | Inspect the sign bit, then fill or clear the upper bits explicitly. |
| `CanFoldSignedDivision` | Check masked operands for zero and the minimum signed value divided by minus one. |

In a temporary build, clearing the high bits for negative inputs in
`ReferenceSignExtend` failed at both widths. With `k = 1` and `w = 1`, the
production method returned `-1` and the changed reference returned `1`.
The original postconditions still held, so the failure came from the
[equivalence check](specs.md#comparing-two-implementations).

## Integer overflow

Nine helpers carry both `[NoOverflow]` and `[Pure]` in the self-proof build.

- [OverflowMath](../src/DotNetProve/OverflowMath.cs) checks which signed and
  unsigned interpretations to test given the available type information.
  It verifies that addition and subtraction get an extra bit, multiplication
  gets twice the operand width, and comparisons across integer conversions
  have room for both values and a sign bit.
- [ConstantBits](../src/DotNetProve/ConstantBits.cs) checks low-bit masks,
  sign extension and the guard for signed division and remainder.
- [InputCases.Union](../src/DotNetProve/Reachability.cs) combines results from
  different ways inputs can share storage. Any witness establishes reachability.
  Impossibility requires every case to be impossible. The runtime test checks all
  nine pairs of answers, including unknowns.
- [SleepCandidates](../src/DotNetProve/ScheduleReduction.cs) checks the subtraction
  used to select workers before the chosen one.
- [SolverTimeout](../src/DotNetProve/SolverTimeout.cs) caps long Z3 timeouts
  before converting seconds to milliseconds. The previous multiplication
  could wrap above 2,147,483 seconds.

In temporary copies, restoring the unchecked timeout multiplication,
using a single operand width for products or reversing the comparison
in `InputCases.Union` failed at both native widths. For the reversed
comparison, the prover found a possible input in one case and an
impossible one in another. The faulty helper discarded the witness.
Independent runtime checks compare the bit operations with `BigInteger`
and test the timeout boundary. The remaining sections describe the broader
self-verification trials on the linked revisions.

## Purity

The self-proof build checks [`[Pure]`](specs.md#checking-purity) on the
production helpers and reference implementations. The normal Release build
omits the attributes.

`ConstantBits`, `IntegerConversions`, `MemoryRanges` and `ScheduleReduction` promise
purity for the whole class. The decoder and type parser mark individual methods. For example, `ReadLocal`
advances its caller's reader, while `SplitArgs` writes only to fresh storage.

In temporary builds, incrementing a static counter in `Mask`, `FixedOperandSize` or
`SplitArgs` left the return value unchanged. The purity check caught each write at
both widths.

## Constant folding

[ConstantBits](../src/DotNetProve/ConstantBits.cs) specifies the low-bit mask, sign
extension, the guard against division or remainder by zero and signed overflow,
signed ordering, zero-operand identities and shifts in both directions,
including counts at least as large as the word.
The mask accepts any nonnegative width. The other width-dependent helpers cover widths 1 through 64.

The runtime checks use `BigInteger` as a separate reference, including every pair
of words through eight bits and boundary values through 64 bits. In temporary
copies the prover caught a mask branch that missed width 64, a logical shift in
sign extension, missing division guards and a shift without the count clamp.

## Schedule reduction

The scheduler checks eligibility against the sleep set and limits workers to
two through four. Monitor checks cover reentrant acquisition, release depth
and the finally regions exited by a jump. [Runtime tests](../tests/self/RuleChecks.cs)
enumerate owners and workers, including attempts to release an unowned lock.

[ScheduleReduction](../src/DotNetProve/ScheduleReduction.cs) checks two decisions
that let the [scheduler](concurrency.md#reducing-the-number-of-schedules) avoid
repeating equivalent worker orderings.

- `Independent` checks one-byte Boolean and four-byte integer accesses at any
  pair of 64-bit offsets. Two reads commute. When at least one access writes,
  the operations must use different regions or disjoint bytes. The contract
  checks individual byte addresses while the implementation compares distances.
- `SleepCandidates` checks each bit of the runnable and sleeping masks for up to
  four workers. Only runnable workers that were already asleep or precede the
  selected worker are candidates. The scheduler then tests independence before
  deferring any candidate.

The previous calculation added the byte count to each offset. For a four-byte
write starting at `ulong.MaxValue - 3`, the exclusive end wrapped to zero.
The calculation classified a read at `ulong.MaxValue - 1` as independent,
even though it reads the third byte. Both native widths exposed the error.
A separate check of the original calculation passed for offsets through
`int.MaxValue`, which covers current field layouts. The counterexample
therefore concerns the general address calculation. We found no missed
schedule from a supported field access.

Runtime checks compare actual byte sets at boundary offsets and enumerate all
256 eligible combinations of runnable mask, sleeping mask and chosen worker.
These local proofs assume correctly resolved fields and worker states.
[Schedule enumeration](../tests/concurrency-enumeration.py) separately compares
selected two-, three- and four-worker outcomes with explicit event orderings.

## Type names

[GenericArgsAt](../src/DotNetProve/TypeNames.cs) returns the first eligible `<`,
or −1 if none exists. An opening bracket at the beginning or immediately after
`/`, `.`, `<` or `,` can start a compiler-generated name. The loop invariant rules
out any earlier eligible bracket. Changing the first acceptable index from 1 to 2
broke that invariant on both widths.

`SplitArgs` calls `ArgumentEnd` at each top-level boundary. The scanner proves its
result is between the start and the string length, and points to a comma or the
end. Two counters in the proof build count opening and closing brackets separately, including `[` and `]` in array ranks.
The loop checks that depth is their difference and that it stops at a comma exactly
when the counts match. Changing the split depth from zero to one broke the assertions
on both widths. Unbalanced input can have negative depth, as in the original parser.

The `SplitArgs` proof uses the contract of `ArgumentEnd`. It checks that the
array is non-null and has between one and `list.Length + 1` entries. After each
append the proof build reads the stored string back and adds its length to a
running total. At loop exit this total plus one comma per boundary equals the
input length. Both widths rejected mutations that skipped the final part, added
an extra part or started every slice at index zero.

The proof build also reads each part back and compares every UTF-16 code unit
with the input slice selected by `ArgumentEnd`. A separate array remembers the
verified strings. The loop invariant requires each previous entry to remain
non-null and keep its reference. After `ToArray`, a quantified assertion checks
the string reference at each output position against that array. Replacing every slice with
a prefix of the same length broke the character check at both widths.
Overwriting an earlier list entry broke the loop invariant. Changing the first
entry after `ToArray` broke the snapshot check at 32 bits. For that mutation the
64-bit solver timed out at 60 seconds per query and found a counterexample
when restricted to the empty input. The unmodified proof has no such restriction.

An additional run with `--widths 16` proved 504 helpers and refuted `SplitArgs`.
For a 32,767-character input the verification array alone would need 32,768
two-byte references, or 65,536 bytes. Removing that array in a diagnostic
build also exposed a list growth failure under the loop invariant. A concrete
input of 32,767 commas produces 32,768 empty parts in the production parser,
as confirmed on the host runtime. Its result array would exceed the 16-bit
payload limit. The 32- and 64-bit proofs keep the full input domain.
The host runs the parser even when analyzing a 16-bit assembly.

The slice and snapshot assertions check the implementation. Callers using only the method's
postconditions learn the array's nullness and length bounds. The scanner checks
comma decisions inside its loop, while its contract with `SplitArgs` covers
the index bounds and the comma or end condition.

Runtime checks compare the actual output with a linear search and the original split loop
on all 299,593 strings of length zero through six over `a/.,<>[]`. They also check
512 triples of known arguments, including nested generics, array ranks, empty arguments,
compiler-generated names and Unicode.

## IL decoding

[IlRules](../src/DotNetProve/IlRules.cs) compares named instructions with
numeric encodings for branch behavior, call stack effects, receiver depth,
load and store widths and the instruction sets allowed in summaries. Runtime
checks also use the .NET opcode names to determine integer load widths,
signedness and promotion independently of those encodings.

[IlDecoder](../src/DotNetProve/IlDecoder.cs) has nine result contracts. The fixed operand
widths must match a separate numeric encoding table. The switch size includes
the count and every displacement. The end of a complete instruction must advance
the reader without passing the end of the method. Relative jumps use the end of
the instruction as their base, including the entire table for a switch. The last
three helpers return −1 for invalid results and use wider arithmetic in their
contracts to catch overflow.

In temporary copies, both widths rejected a four-byte operand for `ldc.i8`,
rejection of the largest representable switch, rejection of an exact fit at the
end of a body and acceptance of a jump to the first byte past the body.

The [runtime checks](../tests/self/DecoderChecks.cs) compare widths with
`System.Reflection.Emit.OpCodes` and try truncated instructions and malformed
destinations. Before scanning each method for side effects, the CLI checks the
stream and requires explicit jumps to land on instruction starts, including the
first prefix of a chain. This scan is runtime-tested. The first four proofs cover its
arithmetic. They leave metadata tokens, stack effects and prefix legality unchecked.

Five more contracts cover the slots used by array scans, loop recognition and
F# tail-call induction. `ArgumentLoad` recognizes a direct read. `ArgumentIndex`
also includes stores and address loads. `LocalIndex` identifies all three forms
of access, while `LoadsLocal` and `StoresLocal` exclude address loads. The
contracts compare named opcodes with their numeric encodings and distinguish
implicit slots 0 through 3 from explicit unsigned operands.

Before analysis the decoder checks each slot against the declared counts,
including the receiver of an instance method. Runtime tests check the reader
offset and both sides of each slot boundary, with operands up to 65535. A
temporary build with a wrong argument offset, a missing argument address load,
a wrong local store offset, a misclassified local address load and a missing
long store broke all five contracts at both widths. The proofs cover the slot
calculations. Signature parsing, reader movement and the consumers' control
flow remain outside the contracts.

## Memory layout and bounds

[StorageLimits](../src/DotNetProve/StorageLimits.cs) checks reference sizes,
headers, array and string limits and simultaneous list buffers. Given room
for a fixed number of elements, the growth limit must fit both buffers
and the next count must exceed the available space.

[MemoryRanges](../src/DotNetProve/MemoryRanges.cs) covers four concrete calculations.

- `FieldEnd` appends a byte-aligned field to the logical layout only when its
  ending bit offset fits in an `int`. This layout packs fields without CLR padding.
- `ByteOffset` widens an unsigned index before multiplying by a supported element
  width. The contract checks each width against a shift.
- `FitsRegion` checks that a half-open byte range fits, including the empty range
  at the end. Its contract requires the sum to stay within the region without wrapping.
- `DecimalOverlap` checks intersecting 16-byte writes, including addresses that
  wrap modulo 2⁶⁴ in the SMT memory model. The decimal load optimization may
  skip an earlier write only if the regions are disjoint.

[Runtime checks](../tests/self/MemoryChecks.cs) use `BigInteger` and explicit
sets of addresses as independent references. At both widths, temporary mutations
that rejected a legal final field, multiplied in 32 bits, omitted the size check
or missed one byte of overlap all broke their contracts.

[Allocation tests](../tests/array-limits/ArrayLimits.cs) read IL without allocating
the arrays. They cover element count limits, widening a copy, string references
and the 32-bit address limit. The suite repeats the enum checks without the
referenced assembly and checks a 65,536-byte payload in 16-bit mode.
[Live storage tests](../tests/array-limits/LiveStorage.cs) cover simultaneous
arrays, aliasing, intervening allocations and the 32-bit list growth threshold.
[ZeroCore tests](../tests/zero/ArrayLimits.cs) distinguish input bounds from
the conservative limit on fresh allocations.
The arithmetic proofs cover the concrete helpers.
The symbolic expressions, allocation model and callers still need separate review.

## Numeric conversions

[IntegerConversions](../src/DotNetProve/IntegerConversions.cs) checks the destination
width, signedness, checked source interpretation and stack width against numeric
IL encodings. A checked `.un` conversion reads an unsigned input even when its
destination is signed. A short result is promoted to 32 bits on the evaluation
stack, while a native result retains the target's pointer width.

The endpoint contracts cover signed and unsigned widths from 1 through 64.
Floating-point and decimal conversions form the exclusive upper bound by adding
one to the maximum in `BigInteger` arithmetic. This includes 2⁶⁴ for `ulong`.
[ResizeWord](../src/DotNetProve/ConstantBits.cs) checks which low bits survive a
constant conversion, when the sign bit is replicated and that no bits remain
above the target width.

The [runtime checks](../tests/self/ConversionChecks.cs) compare every opcode
value through 0xffff with the runtime's instruction names at native widths
16, 32 and 64. They check range endpoints and constant resizing against
`BigInteger`. The [conversion specs](../tests/conversions/IntegerCasts.cs)
exercise the compiled IL at all three widths, including the signed and unsigned
64-bit boundaries. The contracts cover the concrete helpers. The symbolic
overflow test, rounding and IL dispatch still rely on the interpreter.

In a temporary build, both native widths rejected all seven changes to the
implementations. These changed an 8-bit destination to 16 bits, swapped signed
and unsigned destinations, missed the first checked `.un` opcode, left a short
on the stack, shifted the signed minimum one bit too far, swapped the maxima,
and reversed the choice between sign and zero extension.

## Findings from the trials

| Issue | Finding | Treatment in this trial |
| --- | --- | --- |
| [#49](https://github.com/OnurGumus/DotNetProve/issues/49) | An unrelated static initializer blocks a pure helper | Keep the production arithmetic in a separate class. |
| [#50](https://github.com/OnurGumus/DotNetProve/issues/50) | Character search lacked a model | Model the first match or absence in the requested suffix, with null and range checks. |
| [#51](https://github.com/OnurGumus/DotNetProve/issues/51) | The string receiver diagnostic hid the unsupported call | Include the member signature in the diagnostic. |
| [#52](https://github.com/OnurGumus/DotNetProve/issues/52) | The splitter needed a local `List<string>` builder | Model a fresh list, its count and elements, and independent `ToArray` snapshots. |
| [#53](https://github.com/OnurGumus/DotNetProve/issues/53) | The splitter needed a string array result | Model fresh arrays and the lengths of inputs and contracted results. |
| [#54](https://github.com/OnurGumus/DotNetProve/issues/54) | A compiler-generated switch prevents loop analysis | Move the character pattern into a helper. |
| [#55](https://github.com/OnurGumus/DotNetProve/issues/55) | Read-only string getters were rejected in annotated loops | Accept framework length and index reads and retain their safety checks. |
| [#58](https://github.com/OnurGumus/DotNetProve/issues/58) | The CLI function shadowed the annotation type | Rename the CLI function to `ProveMethod`. |
| [#59](https://github.com/OnurGumus/DotNetProve/issues/59) | Four repeated index reads led to a solver timeout | Pass the character to the pattern helper once. |
| [#60](https://github.com/OnurGumus/DotNetProve/issues/60) | Character search inside a quantified predicate needs a separate result for each index | Refuse this case until the model can express that dependency. |
| [#61](https://github.com/OnurGumus/DotNetProve/issues/61) | An unconditional back edge prevents loop induction | Give the splitter an explicit condition that includes a final empty slice. |
| [#62](https://github.com/OnurGumus/DotNetProve/issues/62) | The loop checker rejected `List<T>.Count` | Allow the framework getter on modelled lists. |
| [#63](https://github.com/OnurGumus/DotNetProve/issues/63) | `ForAll` skips string elements selected by the predicate index | Carry the id, length and characters through each predicate instance. |
| [#64](https://github.com/OnurGumus/DotNetProve/issues/64) | Predicate analysis treated a list index read as a possible write | Recognize the framework string list indexer and count getter. |
| [#65](https://github.com/OnurGumus/DotNetProve/issues/65) | Storing a variable-length slice lost its text | Relate the stored characters to the source over the slice's full length. |
| [#66](https://github.com/OnurGumus/DotNetProve/issues/66) | Checking character and part indices together slowed the solver | Try witness indices first and keep all instances for the quantified retry. |
| [#68](https://github.com/OnurGumus/DotNetProve/issues/68) | Distinct string classes can contain the same text | Compare every byte when a quantified predicate compares two stored strings of equal length. |
| [#69](https://github.com/OnurGumus/DotNetProve/issues/69) | String array metadata could reuse a scalar parameter name | Use a separate prefix for string array input symbols. |
| [#70](https://github.com/OnurGumus/DotNetProve/issues/70) | A switch in `Ensures` created a temporary local the prover rejected | Put the encoding table in a proof-only helper. |
| [#71](https://github.com/OnurGumus/DotNetProve/issues/71) | The reader could not resolve an `ILOpCode` local | Switch on an integer and cast the opcode constants. |
| [#73](https://github.com/OnurGumus/DotNetProve/issues/73) | A counterexample printed the array length and a scalar with the same name | Label the length as `a.Length` and omit it when the array is null. |
| [#74](https://github.com/OnurGumus/DotNetProve/issues/74) | Truncated opcodes, operands and switch tables caused unhandled exceptions | Check instruction bounds before reading operands and report invalid IL. |
| [#75](https://github.com/OnurGumus/DotNetProve/issues/75) | Unknown opcodes defaulted to zero operand bytes | Reject undefined opcodes before looking up widths. |
| [#76](https://github.com/OnurGumus/DotNetProve/issues/76) | Branches could target the middle of an instruction | Record valid starts and check branch and switch destinations against them. |
| [#77](https://github.com/OnurGumus/DotNetProve/issues/77) | Multiplying a switch count by four could wrap | Check the maximum count before multiplying. |
| [#82](https://github.com/OnurGumus/DotNetProve/issues/82) | An unrelated replay callback was selected for invariant checking | Discover captured writers only when some loaded assembly declares an object invariant. |
| [#83](https://github.com/OnurGumus/DotNetProve/issues/83) | Numeric arrays could exceed the runtime element count | Check new arrays against `Array.MaxLength`. |
| [#84](https://github.com/OnurGumus/DotNetProve/issues/84) | An array payload could occupy the entire 32-bit address space | Check payloads after widening the element count. |
| [#85](https://github.com/OnurGumus/DotNetProve/issues/85) | A logical field layout could overflow an `int` bit width | Refuse layouts before the first unrepresentable field. |
| [#87](https://github.com/OnurGumus/DotNetProve/issues/87) | A callback helper could mutate a captured object whose type was erased | Refuse calls with unknown effects and check the callback for every invariant consumer. |
| [#88](https://github.com/OnurGumus/DotNetProve/issues/88) | Constructors could hide the same writes | Include `newobj` in the refusal and exercise both native widths. |
| [#89](https://github.com/OnurGumus/DotNetProve/issues/89) | List storage could exceed the native address limit | Check the minimum backing array size at construction, growth and copying. |
| [#90](https://github.com/OnurGumus/DotNetProve/issues/90) | A final instruction with a fallthrough path could crash the interpreter | Require a terminal instruction before scanning the body. |
| [#92](https://github.com/OnurGumus/DotNetProve/issues/92) | Captures typed as a base class or interface could hide invariant writes | Scan the callback when the field's runtime type can vary. |
| [#93](https://github.com/OnurGumus/DotNetProve/issues/93) | An async callback could schedule another state machine that writes through a capture | Restrict the scheduling exception to the current generated state machine. |
| [#94](https://github.com/OnurGumus/DotNetProve/issues/94) | A near-limit array could leave no room for its header | Reserve at least three 32-bit words for a CLR vector. |
| [#95](https://github.com/OnurGumus/DotNetProve/issues/95) | A symbolic array could exceed the runtime length limit | Bound input vectors consistently, including aliases, field arrays and string arrays. |
| [#96](https://github.com/OnurGumus/DotNetProve/issues/96) | Several live arrays can exceed the address space together | Count distinct fresh arrays observed to survive other allocations in the same invocation. |
| [#97](https://github.com/OnurGumus/DotNetProve/issues/97) | List growth may temporarily require two backing arrays | Check 32-bit input list growth with a full buffer and capped doubling. |
| [#99](https://github.com/OnurGumus/DotNetProve/issues/99) | A direct callback receiver could hide a derived type | Inspect unsealed receivers as well as fields. |
| [#100](https://github.com/OnurGumus/DotNetProve/issues/100) | Missing interface metadata could hide a captured writer | Treat unresolved reference types as open. |
| [#101](https://github.com/OnurGumus/DotNetProve/issues/101) | Generic null checks on string arrays reported boxing allocations | Preserve the original reference for IL `box`. |
| [#102](https://github.com/OnurGumus/DotNetProve/issues/102) | A global class named `Object` could mask an erased capture | Check the primitive signature before looking up the user type. |
| [#103](https://github.com/OnurGumus/DotNetProve/issues/103) | Payload and header together could reach exactly 2³² bytes | Require the total minimum size to fit a native unsigned integer. |
| [#106](https://github.com/OnurGumus/DotNetProve/issues/106) | An invalid body diagnostic could name multiple constructors | Include the method token, declaring type and signature. |
| [#107](https://github.com/OnurGumus/DotNetProve/issues/107) | A reference array's logical row width can differ from the size of a pointer | Use native pointer width for the physical limits on inputs, aliases and allocations. |
| [#108](https://github.com/OnurGumus/DotNetProve/issues/108) | A struct's logical size may omit padding or a declared size | Skip new nonempty 32-bit arrays with unknown element stride and keep the count bound on inputs. |
| [#109](https://github.com/OnurGumus/DotNetProve/issues/109) | A user-defined field type could be mistaken for a primitive inside a record array | Refuse ambiguous scalar field names before using the layout. |
| [#110](https://github.com/OnurGumus/DotNetProve/issues/110) | Duplicate enum definitions could supply the wrong element width | Refuse conflicting definitions for elements and fields. |
| [#111](https://github.com/OnurGumus/DotNetProve/issues/111) | Shortening an enum name could select an unrelated record layout | Resolve enum storage by full name before shortening primitive names. |
| [#112](https://github.com/OnurGumus/DotNetProve/issues/112) | An unloaded dependency could borrow a local enum's width | Compare the reference scope with the defining assembly. |
| [#113](https://github.com/OnurGumus/DotNetProve/issues/113) | The 16-bit mode accepted impossible allocations | Check the payload against the native unsigned limit. |
| [#114](https://github.com/OnurGumus/DotNetProve/issues/114) | A signed conversion could produce a negative managed length on 16-bit targets | Require each length read to fit a signed native integer in that mode. |
| [#116](https://github.com/OnurGumus/DotNetProve/issues/116) | Four-byte symbolic string IDs overstated the cost of 16-bit list storage | Use the native reference width for growth and copies. |
| [#117](https://github.com/OnurGumus/DotNetProve/issues/117) | An impossible input list count could fail a valid copy | Apply the backing array limit wherever the list count is read. |
| [#118](https://github.com/OnurGumus/DotNetProve/issues/118) | Without CoreLib, an external enum could acquire a primitive's width | Check the reference scope even when no definition was loaded. |
| [#119](https://github.com/OnurGumus/DotNetProve/issues/119) | An unresolved scalar's width could hide an allocation branch | Check reference scope for scalar inputs as well as fields. |
| [#120](https://github.com/OnurGumus/DotNetProve/issues/120) | A global enum could narrow an ordinary primitive parameter | Refuse ambiguous primitive names before selecting enum storage. |
| [#121](https://github.com/OnurGumus/DotNetProve/issues/121) | Optimized F# reductions and scans bypassed the signed length check | Apply the same length obligation when a loop summary consumes a length read. |
| [#122](https://github.com/OnurGumus/DotNetProve/issues/122) | F# can leave a length read inside a library call | Check array folds and predicates even when the compiler does not inline them. |
| [#123](https://github.com/OnurGumus/DotNetProve/issues/123) | LINQ summaries could hide a signed length conversion | Check the managed length before summarizing an array query. |
| [#124](https://github.com/OnurGumus/DotNetProve/issues/124) | A span constructed from an array could bypass the signed length check | Guard non-null array conversions and leave native spans unrestricted by that check. |
| [#125](https://github.com/OnurGumus/DotNetProve/issues/125) | A ZeroCore byte-array copy can exceed the host count bound | Keep the wider input range and test the conservative allocation warning. |
| [#126](https://github.com/OnurGumus/DotNetProve/issues/126) | An unsigned assembly with a framework name could supply an enum with a different width | Check framework identity before borrowing primitive widths. |
| [#128](https://github.com/OnurGumus/DotNetProve/issues/128) | A checked cast could report a false return after throwing | Keep the overflow check and follow only successful conversions to the next instruction. |
| [#130](https://github.com/OnurGumus/DotNetProve/issues/130) | A throwing LINQ predicate could also report a false return | Check the reached element for overflow and require each visited predicate to return before continuing the scan or its caller. |
| [#131](https://github.com/OnurGumus/DotNetProve/issues/131) | Undeclared arguments and locals could crash analysis | Validate slot indices before inspecting method bodies for effects. |
| [#133](https://github.com/OnurGumus/DotNetProve/issues/133) | Tests with explicit counts bypassed signature parsing | Exercise generic and local slot boundaries in generated assemblies. |
| [#135](https://github.com/OnurGumus/DotNetProve/issues/135) | A read-only nested LINQ predicate was reported as a write | Identify nested `Any` and `All` predicates and keep skipping them until their effects can be checked. |
| [#137](https://github.com/OnurGumus/DotNetProve/issues/137) | A checked cast in an eager F# list filter could throw and still let the caller return false | Continue after a match or a miss and stop at the first overflow. |
| [#139](https://github.com/OnurGumus/DotNetProve/issues/139) | Some constant array initializers use `ldtoken` | Use the verified `ByteOffset` and `FitsRegion` helpers to check the size and source range before copying the bytes. |
| [#140](https://github.com/OnurGumus/DotNetProve/issues/140) | A checked conversion from `double` to `byte` in `All` timed out on two elements | Expand short scans of known length in order and check each conversion only if the scan reaches it. |
| [#141](https://github.com/OnurGumus/DotNetProve/issues/141) | A checked cast prevented recognition of an optimized F# predicate over a filtered list | Accept checked conversions in the existing loop shape and check each selected element. |
| [#142](https://github.com/OnurGumus/DotNetProve/issues/142) | A native integer literal in an optimized predicate can add an unchecked `conv.u` | The prover still skips this loop shape. |
| [#143](https://github.com/OnurGumus/DotNetProve/issues/143) | An initializer could have a data location even when .NET rejects its field | Require the field's `HasFieldRVA` flag and test inconsistent metadata on a temporary assembly. |
| [#145](https://github.com/OnurGumus/DotNetProve/issues/145) | Enum array literals can use the same initializer call | Skip the copy until the prover can establish the enum's physical storage type. |
