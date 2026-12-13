module Printing

open System.Diagnostics.Contracts

[<ProveFails("breaks its Ensures")>]
let printedNext (n: int) =
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() > n)
    printf "onur"
    let x = 5
    printf "%A" 5
    n + 1

let boundedNext (n: int) =
    Contract.Requires(n >= 0 && n < System.Int32.MaxValue)
    Contract.Ensures(Contract.Result<int>() > n)
    printfn "progress 100%%"
    printfn "value = %d" n
    n + 1

// Never elide a potentially throwing computation or a user callback.
[<ProveFails("skipped: PrintfFormat")>]
let computedArgument (n: int) =
    printf "%d" (10 / n)
    true

[<ProveFails("skipped: PrintfFormat")>]
let customPrinter (n: int) =
    printf "%a" (fun _ _ -> failwith "callback") n
    true
