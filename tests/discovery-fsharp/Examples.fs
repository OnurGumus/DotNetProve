module ExamplesFs

open System.Data.Common

let divide (n: int) = 100 / n
let at (items: int[]) (index: int) = items[index]
let length (value: string) = value.Length
let identity (n: int) = n
let canApprove reviewer ownRequest = reviewer && not ownRequest
let denyAll (reviewer: bool) = false
let either reviewer admin = reviewer || admin

let keep (arena: Arena) (reader: DbDataReader) =
    use row = arena.OpenObjectScope()
    row.CopyOut(reader.GetString(0))

let escape (arena: Arena) (reader: DbDataReader) =
    use row = arena.OpenObjectScope()
    reader.GetString(0)

let write (values: int[]) (i: int) = values[i] <- 1

let before (first: int) (last: int) = first < last
let size (items: int[]) = items.Length
let fromList (items: ResizeArray<int>) (index: int) = items[index]
let forward (xs: ResizeArray<int>) (position: int) = fromList xs position
