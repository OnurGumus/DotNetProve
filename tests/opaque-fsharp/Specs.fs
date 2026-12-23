module Shipping

open System.Runtime.CompilerServices

type Zone =
    | Local = 0
    | Abroad = 1

[<OpaqueDeterministic; MethodImpl(MethodImplOptions.NoInlining)>]
let fee (zone: Zone) (grams: int) (service: string) = hash (zone, grams, service)

[<OpaqueDeterministic; MethodImpl(MethodImplOptions.NoInlining)>]
let allowed (country: string, express: bool) = express && country.Length > 2

[<MethodImpl(MethodImplOptions.NoInlining)>]
let zoneOf (country: string) = if country = "TR" then Zone.Local else Zone.Abroad

[<Prove>]
let sameFee zone grams service = fee zone grams service = fee zone grams service

[<Prove>]
let sameAnswer country express = allowed (country, express) = allowed (country, express)

[<Prove; OpaqueDeterministic("Shipping::zoneOf")>]
let sameZone country grams = fee (zoneOf country) grams "air" = fee (zoneOf country) grams "air"

[<ProveFails "returns false">]
let ignoresWeight first second = fee Zone.Local first "air" = fee Zone.Local second "air"

[<ProveFails "returns false">]
let alwaysAllowed country = allowed (country, true)

// A method with contracts can call a marked helper. Its proof and those of
// the callers that rely on its contract are conditional on the helper.
type Label = { Zone: Zone; Code: int }

let label (zone: Zone) (grams: int) : Label =
    System.Diagnostics.Contracts.Contract.Ensures(
        System.Diagnostics.Contracts.Contract.Result<Label>().Zone = zone)
    { Zone = zone; Code = fee zone grams "air" }

[<ProveFails "breaks its Ensures">]
let wrongLabel (zone: Zone) (grams: int) : Label =
    System.Diagnostics.Contracts.Contract.Ensures(
        System.Diagnostics.Contracts.Contract.Result<Label>().Code = grams)
    { Zone = zone; Code = fee zone grams "air" }

[<Prove>]
let labelKeepsZone grams = (label Zone.Abroad grams).Zone = Zone.Abroad

// Without a contract or a spec there is nowhere to report the assumption.
[<NoThrow; ProveFails "skipped: [OpaqueDeterministic] requires">]
let quote (grams: int) = fee Zone.Local grams "air"
