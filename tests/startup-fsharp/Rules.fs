namespace Shop
open System
open System.Runtime.CompilerServices

module Rules =
    [<Literal>]
    let Limit = 5

    let private steps = [| 1; 2 |]
    let step (i: int) = steps[i &&& 1]

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let isPlain (text: string) index = text[index] <> '<'

    [<Prove>]
    let addsUpRules (n: int) = n + 1 - 1 = n

    [<Prove>]
    let scansRules (text: string) =
        Prove.Assume(not (isNull text))
        let all = seq { 0 .. text.Length - 1 } |> Seq.forall (fun index -> isPlain text index)
        all || text.Length > 0

    [<ProveFails("skipped: reading a collection initialized in F# startup code")>]
    let readsTable () = step 0 = 1
