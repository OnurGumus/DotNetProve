// Strings: inputs, record fields, literals, =, +, and String's own functions.
module Strings
open System.Diagnostics.Contracts

type Customer = { Name: string; Email: string; Visits: int }

let rename (c: Customer) (name: string) =
    Contract.Requires(not (isNull name) && name.Length > 0)
    Contract.Ensures(Contract.Result<Customer>().Name.Length > 0 && Contract.Result<Customer>().Email = c.Email && Contract.Result<Customer>().Visits = c.Visits)
    { c with Name = name }

[<Prove>]
let lengthNonNeg (s: string) = isNull s || s.Length >= 0

[<Prove>]
let lengthFn (s: string) = String.length s >= 0

[<Prove>]
let equalLiteral (s: string) = s <> "admin" || s.[0] = 'a'

[<ProveFails("returns false")>]
let equalWrong (s: string) = s <> "admin" || s.[1] = 'a'

[<Prove>]
let renamed (c: Customer) =
    let d = rename c "Ada"
    d.Name.Length > 0 && d.Email = c.Email && d.Visits = c.Visits

[<Prove>]
let appended (a: string) (b: string) =
    Prove.Assume(not (isNull a) && not (isNull b) && a.Length < 1000 && b.Length < 1000)
    (a + b).Length = a.Length + b.Length

[<Prove>]
let sameCustomer (c: Customer) = c.Name = c.Name

[<ProveFails("returns false")>]
let differentNames (c: Customer) (d: Customer) = c.Name = d.Name
