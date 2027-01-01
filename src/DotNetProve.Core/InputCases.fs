module DotNetProve.Core.InputCases

open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// One witness establishes reachability across all alias arrangements.
// A remaining unknown prevents a claim of impossibility.
#if SELF_PROOF
[<SelfProof.NoOverflow>]
#endif
[<Pure>]
let Union (left: Reachability) (right: Reachability) =
    Contract.Requires(uint32 left <= uint32 Reachability.Possible)
    Contract.Requires(uint32 right <= uint32 Reachability.Possible)
    Contract.Ensures((Contract.Result<Reachability>() = Reachability.Possible) =
        (left = Reachability.Possible || right = Reachability.Possible))
    Contract.Ensures((Contract.Result<Reachability>() = Reachability.Impossible) =
        (left = Reachability.Impossible && right = Reachability.Impossible))
    Contract.Ensures(Contract.Result<Reachability>() = left || Contract.Result<Reachability>() = right)
    if int left > int right then left else right
