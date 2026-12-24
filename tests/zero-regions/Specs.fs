module Handlers

open System

type ProveAttribute() =
    inherit Attribute()

type ProveFailsAttribute(reason: string) =
    inherit Attribute()

[<Prove>]
let typedHandler (index: int) =
    try
        let values = [| 1 |]
        values[index] = 1 && index = 0
    with :? IndexOutOfRangeException -> index <> 0

[<ProveFails("returns false")>]
let wrongHandler (index: int) =
    try
        let values = [| 1 |]
        values[index] = 1
    with :? IndexOutOfRangeException -> index <> 3

[<EntryPoint>]
let main _ =
    if typedHandler 0 && typedHandler 1 && not (wrongHandler 3) then 0 else 1
