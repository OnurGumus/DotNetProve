module UnknownStartup

// A method call in the file initializer cannot be treated as a constant.
type Sample =
    | At of int
    | Never
    static let first = At System.Environment.TickCount
    static member First = first

[<ProveFails("skipped: the static constructor of UnknownStartup/Sample (a call System.Environment::get_TickCount")>]
let unknownFirst () =
    match Sample.First with
    | At _ -> true
    | Never -> false
