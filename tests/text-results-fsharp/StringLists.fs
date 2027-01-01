module StringLists

open System.Diagnostics.Contracts

let stringLength (xs: string list) =
    Contract.Ensures(Contract.Result<int>() >= 0)
    List.length xs

[<ProveFails("xs = []")>]
let positiveLength (xs: string list) =
    Contract.Ensures(Contract.Result<int>() > 0)
    List.length xs

// This project compiles without nullable annotations.
[<ProveFails("xs = [null]")>]
let presentHead (xs: string list) =
    xs.Length <> 1 || not (isNull xs.Head)

[<ProveFails("xs = [\"one\"; null]")>]
let presentAfterOne (xs: string list) =
    List.length xs <> 2 || xs.Head <> "one" || not (isNull xs.Tail.Head)

[<Prove>]
let tryItem (xs: string list) i =
    match List.tryItem i xs with
    | Some text -> i >= 0 && i < xs.Length && obj.ReferenceEquals(text, xs[i])
    | None -> i < 0 || i >= xs.Length

[<Prove>]
let tryLast (xs: string list) =
    match List.tryLast xs with
    | Some text ->
        not xs.IsEmpty && obj.ReferenceEquals(text, List.last xs)
        && obj.ReferenceEquals(text, xs[xs.Length - 1])
    | None -> xs.IsEmpty

[<ProveFails("xs = [null]")>]
let presentLast (xs: string list) =
    match List.tryLast xs with
    | Some text when xs.Length = 1 -> not (isNull text)
    | _ -> true

[<Throws(typeof<System.ArgumentException>)>]
let lastOrThrow (xs: string list) = List.last xs

[<Prove>]
let singleton (xs: string list) =
    match List.tryExactlyOne xs with
    | None -> xs.Length <> 1
    | Some s -> xs.Length = 1 && obj.ReferenceEquals(s, List.exactlyOne xs)

[<ProveFails("xs = [null]")>]
let presentSingleton (xs: string list) =
    match List.tryExactlyOne xs with Some s -> not (isNull s) | None -> true

[<Prove>]
let partitionAt (xs: string list) n =
    n < 0 || n > xs.Length ||
    let left, right = List.take n xs, List.skip n xs
    left.Length = n && right.Length = xs.Length - n && left @ right = xs

[<Prove>]
let truncate (xs: string list) n i =
    let prefix = List.truncate n xs
    prefix.Length = min xs.Length (max 0 n) &&
    (i < 0 || i >= prefix.Length || obj.ReferenceEquals(prefix[i], xs[i]))

[<Prove>]
let skip (xs: string option list) n =
    n > xs.Length || (List.skip n xs).Length = xs.Length - max 0 n

[<Prove>]
let zeroCount () =
    let xs = Unchecked.defaultof<string list>
    List.isEmpty (List.take 0 xs) && List.isEmpty (List.truncate 0 xs) &&
    isNull (box (List.skip 0 xs))

// Shape checks must not force a model for values the proof never reads.
[<Prove>]
let optionalStrings (xs: string option list) =
    List.isEmpty xs = (List.length xs = 0)

[<ProveFails("xs = []")>]
let positiveOptionalLength (xs: string option list) = xs.Length > 0

[<Prove>]
let stringPairs (xs: (string * string) list) =
    List.length (List.rev xs) = xs.Length

[<Prove>]
let nestedStrings (xs: string list list) =
    List.isEmpty xs || (List.tail xs).Length = xs.Length - 1

[<Prove>]
let containsText (xs: string list) text =
    List.contains text xs = List.exists (fun value -> value = text) xs

[<Prove>]
let containsLiteral (s: string) =
    List.contains s ["alpha"; null; "beta"] = (s = "alpha" || isNull s || s = "beta")

[<Prove>]
let firstLiteral () =
    List.find (fun (s: string) -> not (isNull s) && s.Length > 1) ["a"; null; "bc"; "de"] = "bc"

[<ProveFails("xs = [null]")>]
let excludesNull (xs: string list) =
    xs.Length <> 1 || not (List.contains null xs)

[<Prove>]
let firstNull (xs: string list) =
    match List.tryFind isNull xs with
    | None -> not (List.exists isNull xs)
    | Some text -> isNull text && isNull (List.find isNull xs)

[<Prove>]
let firstPresent (xs: string list) =
    xs.IsEmpty || isNull xs.Head ||
    obj.ReferenceEquals(List.find (fun text -> not (isNull text)) xs, xs.Head)

[<Throws(typeof<System.Collections.Generic.KeyNotFoundException>)>]
let nullOrThrow (xs: string list) = List.find isNull xs

[<ProveFails("List.find has no matching element")>]
let missingText (xs: string list) =
    xs.Length <> 1 || not (isNull xs.Head) ||
    isNull (List.find (fun text -> not (isNull text)) xs)

[<Prove>]
let measured (xs: string list) i =
    let lengths = List.map (fun (s: string) -> if isNull s then -1 else s.Length) xs
    lengths.Length = xs.Length &&
    (i < 0 || i >= xs.Length || lengths[i] = (if isNull xs[i] then -1 else xs[i].Length))

[<ProveFails("reads the Length of null")>]
let unsafeLengths (xs: string list) =
    List.length (List.map (fun (s: string) -> s.Length) xs) = xs.Length

[<Prove>]
let tailOfCons (xs: string list) (s: string) =
    xs.Length = System.Int32.MaxValue || (s :: xs).Tail = xs

[<ProveFails("xs = [\"\\ud800\"]")>]
let loneListSurrogate (xs: string list) =
    xs.Length <> 1 || isNull xs.Head || xs.Head.Length <> 1 || xs.Head[0] <> char 0xd800

[<ProveFails("xs = [\"\\ud83d\\ude00\"]")>]
let listSurrogatePair (xs: string list) =
    xs.Length <> 1 || xs.Head <> "\U0001F600"

[<Prove>]
let compareEqual (xs: string list) (ys: string list) =
    (List.compareWith compare xs ys = 0) = (xs = ys)

[<Prove>]
let compareLengths (xs: string list) (ys: string list) =
    List.compareWith (fun _ _ -> 0) xs ys = compare xs.Length ys.Length

[<Prove>]
let compareHeads (xs: string list) (ys: string list) =
    xs.IsEmpty || ys.IsEmpty || xs.Head = ys.Head ||
    List.compareWith compare xs ys = compare xs.Head ys.Head

[<Prove>]
let compareAfterPrefix (xs: string list) (ys: string list) =
    xs.Length <> 2 || ys.Length <> 2 || xs.Head <> ys.Head ||
    List.compareWith compare xs ys = compare xs[1] ys[1]

[<Prove>]
let compareNull (xs: string list) =
    xs.Length = System.Int32.MaxValue ||
    List.compareWith compare (null :: xs) ("a" :: xs) < 0

[<Prove>]
let compareReversed () =
    List.compareWith (fun a b -> System.String.CompareOrdinal(b, a))
        ["a"; "z"] ["a"; "b"] = System.String.CompareOrdinal("b", "z")

[<ProveFails("returns false")>]
let comparisonIsSign () =
    List.compareWith compare ["a"] ["z"] = -1

[<Prove>]
let compareLiteralPrefix (xs: string list) =
    xs <> ["a"] || List.compareWith compare xs ["ab"] = List.compareWith compare ["a"] ["ab"]

[<Prove>]
let compareLiteralReversed (xs: string list) =
    xs <> ["ab"] || List.compareWith compare ["a"] ["ab"] = -List.compareWith compare xs ["a"]

// On .NET 10 the second code unit of "a" is the terminator.
[<Prove>]
let literalPrefixMagnitude () =
    List.compareWith compare ["a"] ["ab"] = -98 &&
    List.compareWith compare ["z"; "ab"] ["z"; "a"] = 98

[<ProveFails("List.take past the end of a list")>]
let takePastEnd () = List.take 3 ["a"; "b"]

[<ProveFails("List.skip past the end of a list")>]
let skipPastEnd () = List.skip 3 ["a"; "b"]
