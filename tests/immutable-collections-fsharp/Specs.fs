module ImmutableSpecs

open System.Collections.Immutable
open System.Diagnostics.Contracts

[<Prove>]
let addKeepsOld (items: ImmutableList<int>) (x: int) =
    Contract.Requires(items.Count < 100)
    let more = items.Add x
    more.Count = items.Count + 1 && more[items.Count] = x

[<ProveFails("returns false")>]
let addChangesOld (items: ImmutableList<int>) (x: int) =
    Contract.Requires(items.Count < 100)
    let before = items.Count
    items.Add x |> ignore
    items.Count = before + 1

[<Prove>]
let replaces (items: ImmutableArray<int>) (i: int) (x: int) =
    Contract.Requires(not items.IsDefault && i >= 0 && i < items.Length)
    let changed = items.SetItem(i, x)
    changed[i] = x && changed.Length = items.Length

[<ProveFails("uses a default ImmutableArray")>]
let mayBeDefault (items: ImmutableArray<int>) = items.Length >= 0

[<Prove>]
let setsPrice ([<DefaultComparer>] prices: ImmutableDictionary<string, int>) (name: string) (price: int) =
    Contract.Requires(name.Length > 0)
    let changed = prices.SetItem(name, price)
    changed[name] = price && (prices.ContainsKey name || changed.Count = prices.Count + 1)

[<ProveFails("returns false")>]
let setAddsOne ([<DefaultComparer>] prices: ImmutableDictionary<string, int>) (name: string) =
    Contract.Requires(name.Length > 0)
    prices.SetItem(name, 1).Count = prices.Count + 1

[<Prove>]
let joins ([<DefaultComparer>] a: ImmutableHashSet<int>) ([<DefaultComparer>] b: ImmutableHashSet<int>) (x: int) =
    a.Union(b).Contains x = (a.Contains x || b.Contains x)

[<ProveFails("returns false")>]
let joinsBoth ([<DefaultComparer>] a: ImmutableHashSet<int>) ([<DefaultComparer>] b: ImmutableHashSet<int>) (x: int) =
    a.Union(b).Contains x = (a.Contains x && b.Contains x)

// A record with an immutable list, changed by copying.
type Cart = { Items: ImmutableList<int>; Total: int }

[<Prove>]
let addsToCart (cart: Cart) (price: int) =
    Contract.Requires(cart.Items.Count < 100)
    let more = { cart with Items = cart.Items.Add price }
    more.Items.Count = cart.Items.Count + 1 && more.Items[cart.Items.Count] = price && more.Total = cart.Total

[<ProveFails("returns false")>]
let addsToOldCart (cart: Cart) (price: int) =
    Contract.Requires(cart.Items.Count < 100)
    let more = { cart with Items = cart.Items.Add price }
    more.Items.Count = cart.Items.Count

[<Prove>]
let nullTest (items: ImmutableList<int> | null) = match items with null -> true | some -> some.Count >= 0

[<ProveFails("calls ImmutableList.get_Count on null")>]
let nullTestWrong (items: ImmutableList<int> | null) = match items with null -> Unchecked.nonNull(items).Count >= 0 | _ -> true

[<Sealed>]
type Car() =
    let mutable running = false
    member _.IsRunning = running
    member this.Start() =
        Contract.Requires(not this.IsRunning)
        Contract.Ensures(this.IsRunning)
        running <- true

[<Prove>]
let startsParked (cars: ImmutableArray<Car>) =
    Contract.Requires(not cars.IsDefault)
    Contract.Ensures(Contract.ForAll(cars, fun c -> c.IsRunning))
    for car in cars do
        if not car.IsRunning then car.Start()

// The same car can be there twice.
[<ProveFails("breaks the Requires of ImmutableSpecs/Car::Start")>]
let startsAll (cars: ImmutableArray<Car>) =
    Contract.Requires(not cars.IsDefault && Contract.ForAll(cars, fun c -> not c.IsRunning))
    for car in cars do car.Start()

[<Prove>]
let startsList (cars: ImmutableList<Car>) =
    Contract.Ensures(Contract.ForAll(cars, fun c -> c.IsRunning))
    for car in cars do
        if not car.IsRunning then car.Start()
