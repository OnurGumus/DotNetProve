module CounterComposition

let visits rows columns enabled =
    let mutable total = 0L
    let mutable i = 0
    while i < rows do
        let mutable j = 0
        while j < columns do
            if enabled then total <- total + 1L
            j <- j + 1
        i <- i + 1
    total

[<Prove; NoThrow; NoOverflow>]
let enabledCells rows columns enabled =
    let expected = if enabled && rows > 0 && columns > 0 then int64 rows * int64 columns else 0L
    visits rows columns enabled = expected

[<ProveFails("returns false")>]
let countedWhenDisabled rows columns =
    Prove.Assume(rows = 1 && columns = 2)
    visits rows columns false = 2L
