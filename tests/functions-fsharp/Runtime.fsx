// Run the compiled helpers independently of the symbolic fold and closure models.
open HigherOrder

let check name actual = if not actual then failwith name

for flag in [false; true] do
    check "returned closure" (returnedClosure flag 7)
    check "same closure body" (sameBodyDifferentCapture flag 2 9)
    check "selected effects" (branchEffects flag)
    check "selected folder" (selectedFolder flag [1..200])

let inputs = [1..200]
check "list predicate" (countList (fun x -> x > 150) inputs = 50)
check "array predicate" (countArray (fun x -> x > 150) (List.toArray inputs) = 50)
check "array foldBack" (backwardArrayLength (List.toArray inputs))
check "empty seed" (emptyBack 19)
check "write order" (orderedCapture () && reverseCapture () && readAfterWrite ())
check "filtered foldBack" (filteredBack ())
check "filtered membership" (Pipelines.excludesFilteredText ["abc"])
check "discarded match" (not (Pipelines.filteredContainsUnchanged ["abc"]))
check "wrong branch" (not (ignoresBranch false))
check "wrong order" (not (forwardOrder ()) && not (reverseArrayOrder ()))
check "mutable counterexample" (not (changingCapture [1]))
try
    failingCallback () |> ignore
    failwith "Expected division by zero in the callback"
with :? System.DivideByZeroException -> ()

open Pipelines

// Compare the actual compiled pipeline against a separate traversal.
let army = [ for power in -100 .. 100 -> { Hp = power % 3; Power = power } ]
for armor in [System.Int32.MinValue; -1; 0; 1; 50; 99; 100; System.Int32.MaxValue] do
    let mutable expected = 0
    for unit in army do
        if unit.Hp > 0 && unit.Power > armor then expected <- expected + 1
    check "damage count" (damageFromUnits armor army = expected)
    check "partial application" (delayedCall armor 4 && selectedPartial true armor 7 && selectedPartial false 7 armor)
    check "composition" (compositionOrder armor 4 && composedPredicate armor inputs)
    check "search" (earliest armor && firstOrNone armor inputs && filteredSearch armor inputs)

check "short circuit" (stopsAtFirst () && emptySearch ())
check "first match" (not (wrongMatch ()))
check "mapped singleton" (not (ignoresMap [1]))
check "singleton damage" (singletonDamage 2 [{ Hp = 1; Power = 3 }])
check "mutable mapper" (not (changingMapper [1]))
check "mutable predicate" (not (changingPredicate [1]))
check "filter before map" (excludedZero [0; 1; 0; 2] = 9)
let throws name run =
    try
        run ()
        failwith name
    with :? System.DivideByZeroException -> ()
throws "eager map" (fun () -> eagerMap () |> ignore)
throws "search" (fun () -> reachesZero () |> ignore)
throws "record map" (fun () -> uncheckedRecordDivision [{ Hp = 1; Power = 0 }] |> ignore)

open Pipelines.Battle
check "blocked attack" (step Ready (Attack 3) = Ready)
check "attack counterexample" (step Ready (Attack 2) = Hit)

open InferredPurity

let scores = [-100 .. 100]
let sample = List.toArray scores
for limit in [System.Int32.MinValue; -100; 0; 1; 100; System.Int32.MaxValue] do
    let rule = { Limit = limit }
    let expected = scores |> List.filter (fun x -> x > limit) |> List.length
    check "named helper" (Array.fold (score limit) 0 sample = expected)
    check "record query" (count rule.Accepts scores = expected && rule.Limit = limit)
    check "array predicate" (arrayQuery limit sample)
    check "map before write" (capturedSnapshot rule scores)
    check "captured cell" (capturedCell limit scores)
check "read after mutation" (not (staleQuery ()))
check "different callbacks" (not (differentEffects { Limit = 0 } [1; 2]))
check "array predicate write" (not (arrayWriter { Limit = 0 } [|1|]))
check "indirect write" (not (indirectWriter [2]))
check "concrete write" (not (concreteWriter ()))
check "short-circuit through helper" (stopsEarly ())
throws "division inside helper" (fun () -> reachesBadItem () |> ignore)
check "unchecked arithmetic" (increment System.Int32.MaxValue = System.Int32.MinValue)

for b in [true; false] do
    check "generic Boolean text" (Interpolation.genericBoolean b)
    check "Boolean text" (Interpolation.boolHole b)
    check "Boolean length witness" (Interpolation.wrongBool b = b)
    check "mixed holes" (Interpolation.multipleHoles System.UInt64.MaxValue b)
    check "captured holes" (Interpolation.captured System.UInt32.MaxValue b)
for n in [System.Int32.MinValue; -1; 0; 9; 10; System.Int32.MaxValue] do
    check "generic label" (Interpolation.positive n)
    check "invariant length" (Interpolation.stringOfIntHole n)
check "generic capture" (Interpolation.genericCapture ())
check "wrong generic label" (not (Interpolation.wrongLabel ()))
check "generic number" (Interpolation.genericNumber 0u && Interpolation.genericNumber System.UInt32.MaxValue)
check "limit" (Interpolation.intHole (String.replicate 128 "a") && Interpolation.intHole (String.replicate 129 "a"))
check "real lengths" (Interpolation.realHoles System.Decimal.MinValue System.Double.MinValue)
throws "division in a hole" (fun () -> Interpolation.unsafeHole 0 |> ignore)

for flag in [true; false] do
    for n in [0u; System.UInt32.MaxValue] do
        check "conditional hole" (Interpolation.conditionalHole flag n)
        check "five components" (Interpolation.fiveComponents n)

// A culture component fits a 16-bit string on its own. Adding even a
// single digit can exceed the model's 32,767-character limit.
let originalCulture = System.Globalization.CultureInfo.CurrentCulture
try
    let custom = originalCulture.Clone() :?> System.Globalization.CultureInfo
    custom.NumberFormat.NegativeSign <- String.replicate 32767 "-"
    custom.NumberFormat.NumberDecimalSeparator <- String.replicate 32767 "."
    System.Globalization.CultureInfo.CurrentCulture <- custom
    let formattedLength value =
        let text = sprintf (PrintfFormat<string, unit, string, string, 'T>(
            "%P()", [| box (value: 'T) |], Unchecked.defaultof<_>))
        text.Length
    check "oversized negative sign" (formattedLength -1 = 32768)
    check "oversized decimal separator" (formattedLength 1.5M = 32769)
    check "oversized double separator" (formattedLength 1.5 = 32769)
finally
    System.Globalization.CultureInfo.CurrentCulture <- originalCulture

check "live capture" (Interpolation.liveCapture ())
for b in [true; false] do
    check "cached Boolean text" (Interpolation.cachedBoolean b)
for text in [null; ""; "x"] do
    check "singleton concatenation" (Interpolation.singletonConcat text)
