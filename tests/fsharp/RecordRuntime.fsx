// Execute the compiled specs independently of the symbolic record model.
// The negative inductive claim has no replayable model when it is skipped.
open FilterChecks

let check message actual = if not actual then failwith message

check "the identity fold lost its seed" (not (listSeed [{ Count = 42 }]))
let seed = { Active = true; Count = 42; Total = -12345678901234L }
for n in [0; 1; 8; 9; 100] do
    check $"field preservation at length {n}" (listSeedFields [seed] [1..n])

let row : Item = { Name = "Ada"; Ids = [1; 2] }
let other : Item = { Name = "Ben"; Ids = [] }
for present in [true; false] do
    check "nullable subsequence" (nullableSubsequence row present = present)
    check "nullable filter" (nullableFilter row present = present)
    check "equal null records" (bothNullRows row other present)
