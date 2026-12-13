module RowsFs

open System.Data.Common

[<NoEscape>]
let nameLength (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    reader.GetString(0).Length

[<NoEscape>]
let keepCopy (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    scope.CopyOut(reader.GetString(0))

[<NoEscape>]
let returnRow (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    reader.GetString(0)
