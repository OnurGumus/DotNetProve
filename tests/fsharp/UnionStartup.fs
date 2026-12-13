module UnionStartup

open System.Diagnostics.Contracts

type Absolute =
    private
    | Kelvin of k: int
    | Off
    static let zero = Kelvin 0
    static let room = Kelvin 293
    static let mutable offset = 273
    static let mutable current = Kelvin 1
    static member Offset = offset
    static member Current = current
    static member Reset() = current <- Off
    static member Zero = zero
    static member Room = room
    [<ContractInvariantMethod>]
    member private t.ObjectInvariant() =
        Contract.Invariant(match t with Kelvin k -> k >= 0 | Off -> true)

[<Prove>]
let staticTemperatures () =
    match Absolute.Zero, Absolute.Room with
    | Kelvin a, Kelvin b -> a = 0 && b = 293
    | _ -> false

[<ProveFails("returns false")>]
let roomIsZero () =
    match Absolute.Room with
    | Kelvin k -> k = 0
    | _ -> false

// Another method can overwrite the startup value.
[<ProveFails("skipped: static field UnionStartup/Absolute::current")>]
let mutableTemperature () =
    match Absolute.Current with
    | Kelvin k -> k = 1
    | _ -> false

[<Pure>]
let initialOffset () =
    Contract.Ensures(Contract.Result<int>() = 273)
    Absolute.Offset
