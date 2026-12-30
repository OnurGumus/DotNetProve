module Split

// Exercise null checks even on slots declared non-null by the framework.
#nowarn "3261"

open System
open System.Diagnostics.Contracts

let secondPart (text: string) =
    Contract.Ensures(Contract.Result<string>().Length <= text.Length)
    match text.Split '.' with
    | [| _; second |] -> second
    | _ -> ""

[<Prove>]
let secondPartIsNeverLonger (text: string) =
    (secondPart text).Length <= text.Length

[<Prove>]
let parts (text: string) (separator: char) (i: int) =
    let fields = text.Split separator
    not (isNull fields) && fields.Length >= 1 && fields.Length <= text.Length + 1
    && (i < 0 || i >= fields.Length ||
        (not (isNull fields[i]) && fields[i].Length <= text.Length && not (fields[i].Contains separator)))

[<Prove>]
let allParts (text: string) =
    let fields = text.Split '.'
    Contract.ForAll(0, fields.Length, fun i -> not (isNull fields[i]) && fields[i].Length <= text.Length && not (fields[i].Contains '.'))

[<Prove>]
let emptyParts () =
    let fields = ".a..".Split '.'
    fields.Length = 4 && fields[0] = "" && fields[1] = "a" && fields[2] = "" && fields[3] = ""
    && ("".Split '.').Length = 1

[<Prove>]
let fresh (text: string) =
    // Keep two live arrays within the 32-bit address space.
    Prove.Assume(text.Length <= 1000)
    let a = text.Split '.'
    let b = text.Split '.'
    a[0] <- Unchecked.defaultof<string>
    isNull a[0] && not (isNull b[0])

[<ProveFails("returns false")>]
let neverTwo (text: string) =
    (text.Split '.').Length <> 2

[<Prove>]
let noInventedParts (text: string) =
    text <> "a" || (text.Split '.').Length = 1

[<Prove>]
let splitBeforeLiteral (text: string) =
    let count = (text.Split '.').Length
    text <> "a" || count = 1

[<Prove>]
let samePartition (text: string) (separator: char) =
    (text.Split separator).Length = (text.Split separator).Length
    && (text.Split separator)[0] = (text.Split separator)[0]

// The bounds alone cannot prove this, and an invented part is not a witness.
[<ProveFails("skipped: framework text result inconclusive")>]
let noInventedDelimiter (text: string) =
    text.Length <> 1 || text[0] = '.' || (text.Split '.').Length = 1

[<ProveFails("calls Split of null")>]
let nullInput () = (Unchecked.defaultof<string>.Split '.').Length > 0

[<ProveFails("skipped: String.Split requires StringSplitOptions.None")>]
let otherOptions (text: string) =
    (text.Split('.', StringSplitOptions.RemoveEmptyEntries)).Length >= 0
