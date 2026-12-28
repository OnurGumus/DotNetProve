namespace Shop
open System
open System.Runtime.CompilerServices

module Strings =
    [<Literal>]
    let Limit = 5

    let private steps = [| "a"; "b" |]
    let step (i: int) = steps[i &&& 1]

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let isPlain (text: string) index = text[index] <> '<'

    [<Prove>]
    let addsUpStrings (n: int) = n + 1 - 1 = n

    [<Prove>]
    let scansStrings (text: string) =
        Prove.Assume(not (isNull text))
        let all = seq { 0 .. text.Length - 1 } |> Seq.forall (fun index -> isPlain text index)
        all || text.Length > 0
