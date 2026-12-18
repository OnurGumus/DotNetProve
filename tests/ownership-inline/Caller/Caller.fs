module Caller

open System.Runtime.CompilerServices

// The source uses data after its transfer. The compiled method only reads
// two lengths, so it must not be reported as proved.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let afterLibraryMove ([<Owned>] data: byte[]) =
    let n = Library.consume data
    n + data.Length
