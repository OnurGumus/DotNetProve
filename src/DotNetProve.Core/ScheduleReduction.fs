module DotNetProve.Core.ScheduleReduction

open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

[<Literal>]
let MaxWorkers = 4

// The scheduler resolves both locations before asking if two steps commute.
[<Pure; NoCompilerInlining>]
let Independent sameRegion eitherWrites (a: uint64) aBytes (b: uint64) bBytes =
    Contract.Requires(aBytes = 1 || aBytes = 4)
    Contract.Requires(bBytes = 1 || bBytes = 4)
    // Overlap means one field starts at a byte of the other field.
    Contract.Ensures(Contract.Result<bool>() =
        (not sameRegion || not eitherWrites ||
         (a <> b &&
          (aBytes = 1 || (a + 1UL <> b && a + 2UL <> b && a + 3UL <> b)) &&
          (bBytes = 1 || (b + 1UL <> a && b + 2UL <> a && b + 3UL <> a)))))
    // Distances wrap with logical addresses. The exclusive end may be zero.
    not eitherWrites || not sameRegion || (b - a >= uint64 aBytes && a - b >= uint64 bBytes)

// Earlier runnable siblings and already sleeping workers are candidates.
// The scheduler still checks independence before deferring any of them.
#if SELF_PROOF
[<SelfProof.NoOverflow>]
#endif
[<Pure; NoCompilerInlining>]
let SleepCandidates runnable sleeping chosen =
    Contract.Requires(runnable >= 0 && runnable <= 15)
    Contract.Requires(sleeping >= 0 && sleeping <= 15)
    Contract.Requires(chosen >= 0 && chosen < MaxWorkers)
    Contract.Requires((runnable &&& ~~~sleeping &&& (1 <<< chosen)) <> 0)
    Contract.Ensures((Contract.Result<int>() &&& ~~~runnable) = 0)
    Contract.Ensures(((Contract.Result<int>() &&& 1) <> 0) = ((runnable &&& 1) <> 0 && (chosen > 0 || (sleeping &&& 1) <> 0)))
    Contract.Ensures(((Contract.Result<int>() &&& 2) <> 0) = ((runnable &&& 2) <> 0 && (chosen > 1 || (sleeping &&& 2) <> 0)))
    Contract.Ensures(((Contract.Result<int>() &&& 4) <> 0) = ((runnable &&& 4) <> 0 && (chosen > 2 || (sleeping &&& 4) <> 0)))
    Contract.Ensures((Contract.Result<int>() &&& 8) = (runnable &&& sleeping &&& 8))
    runnable &&& (sleeping ||| ((1 <<< chosen) - 1))

[<Pure; NoCompilerInlining>]
let ValidWorkers count instance =
    Contract.Ensures(Contract.Result<bool>() = (not instance && (count = 2 || count = 3 || count = 4)))
    not instance && count >= 2 && count <= MaxWorkers

// Every runnable worker is either eligible or sleeping, never both.
[<Pure; NoCompilerInlining>]
let Eligible (runnable: int) sleeping =
    Contract.Ensures((Contract.Result<int>() &&& sleeping) = 0)
    Contract.Ensures((Contract.Result<int>() ||| (runnable &&& sleeping)) = runnable)
    runnable &&& ~~~sleeping

[<Pure; NoCompilerInlining>]
let CanAcquire owner worker =
    Contract.Requires(owner >= -1 && owner < MaxWorkers && worker >= 0 && worker < MaxWorkers)
    Contract.Ensures(not (Contract.Result<bool>()) = (owner >= 0 && owner <> worker))
    owner = -1 || owner = worker

// A failed release never frees a lock. Zero removes the final owner.
[<Pure; NoCompilerInlining>]
let ReleaseDepth owner worker depth =
    Contract.Requires(depth >= 0 && (depth = 0) = (owner = -1))
    Contract.Requires(worker >= 0 && worker < MaxWorkers)
    Contract.Ensures((Contract.Result<int>() = -1) = (depth = 0 || worker <> owner))
    Contract.Ensures(Contract.Result<int>() = -1 || Contract.Result<int>() >= 0 && Contract.Result<int>() + 1 = depth)
    if owner = worker then depth - 1 else -1

// A leave runs exactly the finally handlers for the regions it exits.
[<Pure; NoCompilerInlining>]
let ExitsRegion (source: int) (target: int) offset length =
    Contract.Requires(offset >= 0 && length >= 0)
    Contract.Ensures(Contract.Result<bool>() =
        (source >= offset && int64 source < int64 offset + int64 length &&
         (target < offset || int64 target >= int64 offset + int64 length)))
    source >= offset && source - offset < length && (target < offset || target - offset >= length)
