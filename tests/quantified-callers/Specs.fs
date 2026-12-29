module Codes
open System
open System.Text
open System.Globalization
open System.Diagnostics.Contracts

let private isHidden (rune: Rune) =
    match Rune.GetUnicodeCategory rune with
    | UnicodeCategory.Control
    | UnicodeCategory.Format -> true
    | UnicodeCategory.SpaceSeparator -> rune.Value <> int ' '
    | _ -> false

let keeps (text: string) (result: Result<string, string>) =
    match result with
    | Ok kept -> kept = text
    | Error error -> error <> ""

let acceptedOnlyIf (allowed: bool) (result: Result<string, string>) =
    match result with
    | Ok _ -> allowed
    | Error _ -> not allowed

let isTrimmed (result: Result<string, string>) =
    match result with
    | Ok text -> text.Trim().Length = text.Length
    | Error _ -> true

let withoutHidden (text: string) : Result<string, string> =
    Contract.Ensures(keeps text (Contract.Result<Result<string, string>>()))
    Contract.Ensures(acceptedOnlyIf (not (Seq.exists isHidden (text.EnumerateRunes()))) (Contract.Result<Result<string, string>>()))
    if Seq.exists isHidden (text.EnumerateRunes()) then Error "hidden" else Ok text

let code (text: string) : Result<string, string> =
    Contract.Requires(text.Length <= 1000)
    Contract.Ensures(keeps text (Contract.Result<Result<string, string>>()))
    Contract.Ensures(isTrimmed (Contract.Result<Result<string, string>>()))
    if text.Trim().Length = text.Length then withoutHidden text else Error "spaces"

// The caller must use the quantified promise to prove the first element.
let allPositive (xs: int[]) =
    Contract.Ensures(Contract.Result<bool>() = Contract.ForAll(0, xs.Length, fun i -> xs[i] > 0))
    Contract.ForAll(0, xs.Length, fun i -> xs[i] > 0)

let needsPromise (xs: int[]) =
    Contract.Requires(xs.Length > 0)
    Contract.Ensures(not (Contract.Result<bool>()) || xs[0] > 0)
    allPositive xs

let tooStrong (xs: int[]) =
    Contract.Requires(xs.Length > 0)
    Contract.Ensures(not (Contract.Result<bool>()) || xs[0] > 1)
    allPositive xs
