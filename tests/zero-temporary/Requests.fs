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

[<NoEscape>]
let echo (id: int) = task {
    do! Temporary.Delay(10)
    return id
}

[<NoEscape>]
let leak (id: int) = task {
    let items = ResizeArray<int>()
    items.Add(id)
    do! Temporary.Delay(10)
    saved <- items
    return id
}

[<NoEscape>]
let register (id: int) = task {
    do! Task.Yield()
    Temporary.Delay(10).UnsafeOnCompleted(null)
    return id
}

[<NoEscape>]
let untracked (id: int) = task {
    Task.Delay(10) |> ignore
    do! Task.Yield()
    return id
}
