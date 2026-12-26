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

// Recreate the two Choice witnesses without relying on literal interning.
let makeText () = System.String("test".ToCharArray())
let text = makeText ()
let x : Choice<string,int> = Choice1Of2 text
let shared : Choice<string,int> = Choice1Of2 text
let distinct : Choice<string,int> = Choice1Of2 (makeText ())
check "shared string" (not (ActivePatterns.sharedChoiceText x shared) && ActivePatterns.distinctChoiceText x shared)
check "distinct strings" (ActivePatterns.sharedChoiceText x distinct && not (ActivePatterns.distinctChoiceText x distinct))

let handle : ActivePatterns.Handle = { Key = 7 }
check "shared handle" (ActivePatterns.arrayReferenceRecord [|handle; handle|])
check "distinct handles with equal fields" (not (ActivePatterns.arrayReferenceRecord [|handle; { Key = 7 }|]))

for flag in [false; true] do
    let choice : Choice<ActivePatterns.FlagCell,unit> = Choice1Of2 { Flag = flag }
    check "record Boolean domain" (ActivePatterns.choiceRecordFlag choice)
    check "true record field counterexample" (ActivePatterns.missesTrueRecordFlag choice = not flag)

// Compare identity counts independently of the marker implementation.
let first : GroupReferences.Part = { Key = 1; Id = 2 }
let clone : GroupReferences.Part = { Key = 1; Id = 2 }
let refs = [first; clone; Unchecked.defaultof<GroupReferences.Part>]
let rec lists n =
    if n = 0 then [[]]
    else [ for x in refs do for xs in lists (n - 1) do yield x :: xs ]
let samples = [0..3] |> List.collect lists
let occurrences xs x = xs |> List.sumBy (fun y -> if obj.ReferenceEquals(x, y) then 1 else 0)
for xs in samples do
    for ys in samples do
        let same = List.forall (fun x -> occurrences xs x = occurrences ys x) refs
        for i in 0..ys.Length do
            let left, right = List.splitAt i ys
            check "reference counts" (Prove.SameReferencesInGroups(xs, [right; []; left]) = same)
check "null groups" (GroupReferences.nulls first)
