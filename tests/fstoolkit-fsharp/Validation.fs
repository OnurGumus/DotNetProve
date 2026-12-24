module Validation

open FsToolkit.ErrorHandling

type FieldError = { Field: string; Code: string }

// FsToolkit references an earlier FSharp.Core than this project.
let requiredName (value: string | null) : Result<string, FieldError list> =
    match value with
    | NonNull text when text.Length > 0 -> Ok text
    | _ -> Error [ { Field = "name"; Code = "REQUIRED" } ]

[<Prove>]
let guardedName (value: string | null) =
    match requiredName value with
    | Ok text -> text.Length > 0 && text = value
    | Error _ -> System.String.IsNullOrEmpty value

[<Prove>]
let nullCases (value: string | null) =
    match value with
    | Null -> isNull value
    | NonNull text -> not (isNull value) && text.Length >= 0

[<ProveFails("value = null")>]
let ignoresNull (value: string | null) =
    match value with
    | Null -> false
    | NonNull _ -> true

type Form =
    { F1: string; F2: string; F3: string; F4: string
      F5: string; F6: string; F7: string; F8: string }

let required field (value: string) : Result<string, FieldError list> =
    match value with
    | null -> Error [ { Field = field; Code = "REQUIRED" } ]
    | text -> Ok text

let allErrors (form: Form) : Result<Form, FieldError list> =
    validation {
        let! a = required "f1" form.F1
        and! b = required "f2" form.F2
        and! c = required "f3" form.F3
        and! d = required "f4" form.F4
        and! e = required "f5" form.F5
        and! f = required "f6" form.F6
        and! g = required "f7" form.F7
        and! h = required "f8" form.F8
        return { F1 = a; F2 = b; F3 = c; F4 = d; F5 = e; F6 = f; F7 = g; F8 = h }
    }

[<Prove>]
let allErrorsOkMeansPresent form =
    match allErrors form with
    | Ok _ ->
        not (isNull form.F1 || isNull form.F2 || isNull form.F3 || isNull form.F4 ||
             isNull form.F5 || isNull form.F6 || isNull form.F7 || isNull form.F8)
    | Error _ -> true

[<Prove>]
let collectsBothEnds form =
    match allErrors form with
    | Error errors when isNull form.F1 && isNull form.F8 -> errors.Length >= 2
    | _ -> true
