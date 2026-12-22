module Library

let inline fromLibrary (score: int) =
    Prove.Assume(score >= 0)
    score

// Only passes on a condition that its caller writes.
let inline assumes condition = Prove.Assume condition
