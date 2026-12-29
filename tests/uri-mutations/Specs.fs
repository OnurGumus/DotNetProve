module Slug
open System
open System.Diagnostics.Contracts

let accepts (text: string) (result: Result<string, string>) =
    match result with
    | Ok _ -> (Uri.EscapeDataString text).Length <= 500
    | Error _ -> (Uri.EscapeDataString text).Length > 500

let strong (text: string) : Result<string, string> =
    Contract.Requires(text.Length <= 128)
    Contract.Ensures(accepts text (Contract.Result<Result<string, string>>()))
    if (Uri.EscapeDataString text).Length <= 500 then Ok text else Error "too long"

// Refuses "" and "a".
let swapped (text: string) : Result<string, string> =
    Contract.Requires(text.Length <= 128)
    Contract.Ensures(accepts text (Contract.Result<Result<string, string>>()))
    if (Uri.EscapeDataString text).Length > 500 then Ok text else Error "too long"

// This contract never checks which branch was chosen.
let weak (text: string) : Result<string, string> =
    Contract.Requires(text.Length <= 128)
    Contract.Ensures(match Contract.Result<Result<string, string>>() with Ok kept -> kept = text | Error _ -> true)
    if (Uri.EscapeDataString text).Length <= 500 then Ok text else Error "too long"

let checkCode (code: string) =
    Contract.Requires(code.Length <= 100000)
    code <> ""

let readPart (part: string) =
    part.Length <= 50 && checkCode (Uri.UnescapeDataString part)
