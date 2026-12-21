module Library

let inline fromLibrary (score: int) =
    Prove.Assume(score >= 0)
    score
