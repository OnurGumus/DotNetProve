module Collections

open System.Collections.Generic
open System.Diagnostics.Contracts

[<Sealed>]
type Car() =
    let mutable running = false
    member _.IsRunning = running
    member this.Start() =
        Contract.Requires(not this.IsRunning)
        Contract.Ensures(this.IsRunning)
        running <- true

[<Prove>]
let startSet (cars: ISet<Car>) =
    Contract.Requires(Contract.ForAll(cars, fun c -> not c.IsRunning))
    Contract.Ensures(Contract.ForAll(cars, fun c -> c.IsRunning))
    for car in cars do car.Start()

[<ProveFails("breaks the Requires of Collections/Car::Start")>]
let startCollection (cars: ICollection<Car>) =
    Contract.Requires(Contract.ForAll(cars, fun c -> not c.IsRunning))
    for car in cars do car.Start()

[<Prove>]
let startDistinct (cars: IList<Car>) =
    Contract.Requires(Contract.ForAll(0, cars.Count, fun i -> not cars[i].IsRunning))
    Contract.Requires(Contract.ForAll(0, cars.Count, fun i ->
        Contract.ForAll(0, i, fun j -> not (obj.ReferenceEquals(cars[i], cars[j])))))
    Contract.Ensures(Contract.ForAll(0, cars.Count, fun i -> cars[i].IsRunning))
    for car in cars do car.Start()

[<ProveFails("breaks its Ensures")>]
let startNone (cars: IList<Car>) =
    Contract.Ensures(Contract.ForAll(0, cars.Count, fun i -> not cars[i].IsRunning))
    for car in cars do
        if not car.IsRunning then car.Start()

[<Prove>]
let startParked (cars: seq<Car>) =
    for car in cars do
        if not car.IsRunning then car.Start()

[<Prove>]
let startBothDistinct (a: Car) (b: Car) =
    Contract.Requires(not a.IsRunning && not b.IsRunning && not (obj.ReferenceEquals(a, b)))
    let cars = ResizeArray<Car>()
    cars.Add a
    cars.Add b
    cars[0].Start()
    cars[1].Start()

[<ProveFails("breaks the Requires of Collections/Car::Start")>]
let startBoth (a: Car) (b: Car) =
    Contract.Requires(not a.IsRunning && not b.IsRunning)
    let cars = ResizeArray<Car>()
    cars.Add a
    cars.Add b
    cars[0].Start()
    cars[1].Start()

[<Prove>]
let addLast (items: IList<int>) (item: int) =
    Contract.Requires(not items.IsReadOnly && items.Count < 100)
    Contract.Ensures(items.Count = Contract.OldValue(items.Count) + 1)
    Contract.Ensures(items[items.Count - 1] = item)
    items.Add item

[<ProveFails("changes a collection that may be read-only")>]
let addUnchecked (items: IList<int>) (item: int) =
    Contract.Requires(items.Count < 100)
    items.Add item

[<ProveFails("breaks its Ensures")>]
let addAlwaysGrows (items: ICollection<int>) (item: int) =
    Contract.Requires(not items.IsReadOnly && items.Count < 100)
    Contract.Ensures(items.Count = Contract.OldValue(items.Count) + 1)
    items.Add item

[<Prove>]
let addTwice (set: ISet<int>) (item: int) =
    Contract.Requires(not set.IsReadOnly && set.Count < 100)
    set.Add item |> ignore
    not (set.Add item)

[<ProveFails("returns false")>]
let addAlwaysNew (set: ISet<int>) (item: int) =
    Contract.Requires(not set.IsReadOnly && set.Count < 100)
    set.Add item

[<Prove>]
let addKey (map: IDictionary<string, int>) (key: string) =
    Contract.Requires(not map.IsReadOnly && not (map.ContainsKey key) && map.Count < 100)
    let before = map.Count
    map.Add(key, 3)
    map[key] = 3 && map.Count = before + 1

[<ProveFails("adds a duplicate dictionary key")>]
let addExistingKey (map: IDictionary<string, int>) (key: string) =
    Contract.Requires(not map.IsReadOnly && map.Count < 100)
    map.Add(key, 3)

[<Prove>]
let startKeys (spaces: IDictionary<Car, int>) =
    Contract.Requires(Contract.ForAll(spaces.Keys, fun c -> not c.IsRunning))
    for car in spaces.Keys do car.Start()

[<Prove>]
let startParkedValues (cars: IDictionary<int, Car>) =
    for key in cars.Keys do
        if not cars[key].IsRunning then cars[key].Start()

[<ProveFails("breaks the Requires of Collections/Car::Start")>]
let startValues (cars: IDictionary<int, Car>) =
    Contract.Requires(Contract.ForAll(cars.Keys, fun k -> not cars[k].IsRunning))
    for key in cars.Keys do cars[key].Start()

[<Prove>]
let valueRule (map: IDictionary<int, int>) =
    Contract.Requires(Contract.ForAll(map.Keys, fun k -> map[k] > 0))
    for key in map.Keys do Contract.Assert(map[key] > 0)

[<ProveFails("fails a Contract.Assert")>]
let wrongValueRule (map: IDictionary<int, int>) =
    Contract.Requires(Contract.ForAll(map.Keys, fun k -> map[k] >= 0))
    for key in map.Keys do Contract.Assert(map[key] > 0)

// Different keys can lead to the same car.
[<ProveFails("breaks the Requires of Collections/Car::Start")>]
let startTwoKeys (cars: IDictionary<string, Car>) (a: string) (b: string) =
    Contract.Requires(a <> b && cars.ContainsKey a && cars.ContainsKey b)
    Contract.Requires(not cars[a].IsRunning && not cars[b].IsRunning)
    cars[a].Start()
    cars[b].Start()

[<Prove>]
let allPositive (items: ResizeArray<int>) =
    Contract.Requires(Contract.ForAll(items, fun x -> x > 0))
    for item in items do Contract.Assert(item > 0)

[<ProveFails("fails a Contract.Assert")>]
let zeroAllowed (items: ResizeArray<int>) =
    Contract.Requires(Contract.ForAll(items, fun x -> x >= 0))
    for item in items do Contract.Assert(item > 0)

[<Prove>]
let sumAdded () =
    let items = ResizeArray<int>()
    items.Add 1
    items.Add 2
    let mutable sum = 0
    for item in items do sum <- sum + item
    sum = 3

[<ProveFails("returns false")>]
let wrongSum () =
    let items = ResizeArray<int>()
    items.Add 1
    items.Add 2
    let mutable sum = 0
    for item in items do sum <- sum + item
    sum = 4
