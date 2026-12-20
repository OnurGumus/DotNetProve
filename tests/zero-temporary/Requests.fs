module Requests

open System.Threading.Tasks

let mutable saved = ResizeArray<int>()

let read id = task {
    let items = ResizeArray<int>()
    items.Add(id)
    do! Task.Yield()
    return items.[0]
}

[<NoEscape>]
let count (id: int) = task {
    let! first = read id
    let! next = read first
    return next
}

let store id = task {
    let items = ResizeArray<int>()
    items.Add(id)
    do! Task.Yield()
    if id < 0 then saved <- items
    return items.[0]
}

[<NoEscape>]
let publish (id: int) = task {
    let! result = store id
    return result
}

[<NoEscape>]
let drop (id: int) = task {
    let! first = read id
    read first |> ignore
    return first
}

[<NoEscape>]
let later (id: int) = task {
    let pending = read id
    do! Task.Yield()
    let! result = pending
    return result
}
