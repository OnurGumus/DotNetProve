namespace Shop

module Writes =
    [<Literal>]
    let Limit = 5
    let private words = [| "first"; "second" |]
    do External.values[0] <- "after"

    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    let matches (text: string) i = text[i] <> '<'

    [<ProveFails("skipped: the static constructor of Shop.Writes")>]
    let externalWrite () = true
