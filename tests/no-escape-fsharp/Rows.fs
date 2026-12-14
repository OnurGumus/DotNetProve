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

let private name (reader: DbDataReader) = reader.GetString(0)

[<NoEscape>]
let measureInLibrary (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    RowHelpers.Measure(name reader)

[<NoEscape>]
let retainInLibrary (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    RowHelpers.Forward(name reader)

[<NoEscape>]
let aliasInLibrary (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    RowHelpers.Identity(name reader)

// IL box on a reference is the identity. Only a value needs a new box.
[<NoEscape>]
let boxOuter (arena: Arena) (text: string) =
    use scope = arena.OpenObjectScope()
    box text

[<NoEscape>]
let boxRow (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    box (reader.GetString(0))

[<NoEscape>]
let boxNumber (arena: Arena) (number: int) =
    use scope = arena.OpenObjectScope()
    box number
