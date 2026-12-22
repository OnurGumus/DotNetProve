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
