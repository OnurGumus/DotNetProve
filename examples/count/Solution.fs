module Solution

let countTo (n: int) =
    let mutable i = 0
    while i < n do
        i <- i + 1
    i

let countPairs (n: int) =
    let mutable total = 0L
    let mutable i = 0
    while i < n do
        let mutable j = 0
        while j < 2 do
            total <- total + 1L
            j <- j + 1
        i <- i + 1
    total
