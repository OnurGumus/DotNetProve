module ExamplesFs

open System.Data.Common

let divide (n: int) = 100 / n
let safeDivide (n: int) = if n = 0 then 0 else 100 / n
let rejectZero (n: int) = if n = 0 then raise (System.ArgumentException()) else n
let divideEither (x: int) (y: int) = x / y
let catchZero (x: int) (y: int) = try x / y with :? System.DivideByZeroException -> 0
let catchAll (x: int) (y: int) = try x / y with :? System.ArithmeticException -> 0
let divideNonZero (x: int) (y: int) = if y = 0 then 0 else x / y
let checkName (name: string) = System.ArgumentException.ThrowIfNullOrEmpty(name)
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
let shadowed (items: ResizeArray<int>) (isNull: int) = items[isNull]
let fromList (items: ResizeArray<int>) (index: int) = items[index]
let forward (xs: ResizeArray<int>) (position: int) = fromList xs position

// The delegate has a generated Invoke. The ordinary method remains editable.
let above (minimum: int) = System.Predicate<int>(fun n -> n > minimum)
let Invoke (n: int) = n > 0
