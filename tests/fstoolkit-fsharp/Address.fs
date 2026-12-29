module AddressValidation

open System
open System.Diagnostics.Contracts
open FsToolkit.ErrorHandling

type Problem = { Field: string; Text: string }

let isRead (limit: int) (value: string) (result: Result<string, Problem list>) : bool =
    match result with
    | Ok text -> String.Equals(text, value) && not (String.IsNullOrWhiteSpace text) && text.Length <= limit
    | Error problems -> List.length problems = 1

let isTrimmed (result: Result<string, Problem list>) : bool =
    match result with
    | Ok text -> text.Trim().Length = text.Length
    | Error _ -> true

let required (limit: int) (field: string) (value: string) : Result<string, Problem list> =
    Contract.Requires(limit >= 0)
    Contract.Ensures(isRead limit value (Contract.Result<Result<string, Problem list>>()))
    Contract.Ensures(isTrimmed (Contract.Result<Result<string, Problem list>>()))
    if String.IsNullOrWhiteSpace value then Error [ { Field = field; Text = "missing" } ]
    elif value.Length > limit then Error [ { Field = field; Text = "too long" } ]
    elif value.Trim().Length <> value.Length then Error [ { Field = field; Text = "spaces" } ]
    else Ok value

type Form = { Name: string; Street: string; City: string }
type Address = { Name: string; Street: string; City: string }

let isFrom (form: Form) (result: Result<Address, Problem list>) : bool =
    match result with
    | Ok address ->
        String.Equals(address.Name, form.Name) && address.Name <> "" && address.Name.Length <= 50
        && String.Equals(address.Street, form.Street) && address.Street <> "" && address.Street.Length <= 50
        && String.Equals(address.City, form.City) && address.City <> "" && address.City.Length <= 50
    | Error problems -> List.length problems <= 4

let readAddress (form: Form) : Result<Address, Problem list> =
    Contract.Ensures(isFrom form (Contract.Result<Result<Address, Problem list>>()))
    validation {
        let! _ = Ok()
        and! name = required 50 "Name" form.Name
        and! street = required 50 "Street" form.Street
        and! city = required 50 "City" form.City
        return { Name = name; Street = street; City = city }
    }
