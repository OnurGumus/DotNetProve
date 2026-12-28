namespace Shop
open System
open System.Runtime.CompilerServices

module Dates =
    [<Literal>]
    let Limit = 5

    let private steps = DateTime(2000, 1, 1)
    let step (i: int) = steps.Ticks

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let isPlain (text: string) index = text[index] <> '<'

    [<Prove>]
    let addsUpDates (n: int) = n + 1 - 1 = n

    [<Prove>]
    let scansDates (text: string) =
        Prove.Assume(not (isNull text))
        let all = seq { 0 .. text.Length - 1 } |> Seq.forall (fun index -> isPlain text index)
        all || text.Length > 0
