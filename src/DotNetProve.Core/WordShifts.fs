module DotNetProve.Core.WordShifts

open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// The CLR uses the low six bits of an Int32 shift count. Keep the
// operands as parameters so the F# compiler does not spill computed
// counts into locals shared by a postcondition and the method body.
#if SELF_PROOF
[<SelfProof.NoThrow; SelfProof.NoOverflow; SelfProof.Deterministic>]
#endif
[<Pure; NoCompilerInlining>]
let Left (word: uint64) (count: int) =
    Contract.Ensures(Contract.Result<uint64>() = (word <<< count))
    word <<< (count &&& 63)

#if SELF_PROOF
[<SelfProof.NoThrow; SelfProof.NoOverflow; SelfProof.Deterministic>]
#endif
[<Pure; NoCompilerInlining>]
let Right (word: uint64) (count: int) =
    Contract.Ensures(Contract.Result<uint64>() = (word >>> count))
    word >>> (count &&& 63)

#if SELF_PROOF
[<SelfProof.NoThrow; SelfProof.NoOverflow; SelfProof.Deterministic>]
#endif
[<Pure; NoCompilerInlining>]
let Arithmetic (word: int64) (count: int) =
    Contract.Ensures(Contract.Result<int64>() = (word >>> count))
    word >>> (count &&& 63)
