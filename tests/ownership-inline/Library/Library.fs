module Library

// Without NoInlining, a Release build of another F# assembly can copy this
// body into its caller. That caller's IL then holds no call to check.
let consume ([<Owned>] data: byte[]) = data.Length
