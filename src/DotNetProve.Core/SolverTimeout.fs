module DotNetProve.Core.SolverTimeout

open System
open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Zero is unlimited. Cap the request before multiplying.
#if SELF_PROOF
[<SelfProof.NoOverflow; SelfProof.Deterministic>]
#endif
[<Pure; NoCompilerInlining>]
let Milliseconds seconds =
    Contract.Requires(seconds >= 0)
    Contract.Ensures(Contract.Result<int>() >= 0)
    Contract.Ensures(int64 (Contract.Result<int>()) = Math.Min(int64 seconds * 1000L, int64 Int32.MaxValue))
    if seconds > Int32.MaxValue / 1000 then Int32.MaxValue else seconds * 1000
