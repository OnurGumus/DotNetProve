namespace N

open System.Runtime.CompilerServices

module Rules =
    let private vowels = set [ 'a'; 'e' ]
    let private formats = [| "a"; "b" |]

    let internal formatCount () = formats.Length

    [<Literal>]
    let internal Skew = 3000000000L

    [<OpaqueDeterministic; MethodImpl(MethodImplOptions.NoInlining)>]
    let internal isVowel (c: char) = vowels.Contains c

    let internal withinLimit limit (text: string) =
        if text.Length <= limit then Ok text else Error $"at most {limit} characters."

module internal Specs =
    [<Prove>]
    let unrelated (s: string) (limit: int) =
        Prove.Assume(not (isNull s) && limit >= 0 && s.Length < 1000)

        match Rules.withinLimit limit s with
        | Ok k -> k.Length <= limit
        | Error _ -> s.Length > limit

    [<ProveFails("skipped: reading a collection initialized in F# startup code")>]
    let usesFormats () = Rules.formatCount () = 2
