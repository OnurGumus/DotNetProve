// Check concrete results independently of the symbolic representations.
open Toolkit
open System.Diagnostics.Contracts

let check name condition = if not condition then failwith name

for a in [System.Int32.MinValue; -1; 0; 1; 2; System.Int32.MaxValue] do
    check "guard" (guarded a && checkValue (Ok a))
    check "option" (increment (Some a) && optional (Ok (Some a)) && traverse (Some a))
    for b in [-1; 0; 1] do
        check "validation" (accumulated a b && zipped a b)
        check "traversal" (allValid a b && sequence a b && traverseOption a b)

check "absent" (increment None && optional (Ok None) && traverse None)
check "error" (optional (Error "missing") && checkValue (Error "bad"))
check "unit" (propagate (Ok ()) && propagate (Error "failed"))
check "field" (roundTrip { Status = Ok () } && roundTrip { Status = Error 42 })
check "unit witness" (not (rejectSuccess (Ok ())))
check "option witnesses" (not (rejectsNone (Ok None)) && not (losesSome 1))
check "order witnesses" (not (swapped 1 0) && not (wrongOrder 2))

// These false claims must stay unresolved until custom equality is modeled.
for equality in [pairEquality; optionEquality; listEquality; nestedEquality] do
    check "custom equality differs from bit equality" (not (equality { N = 0 } { N = 2 }))

let run (work: System.Threading.Tasks.Task<bool>) = work.GetAwaiter().GetResult()

for n in [System.Int32.MinValue; -1; 0; 1; 2; System.Int32.MaxValue] do
    check "taskResult" (run (taskBuilder n) && run (taskMap n) && run (taskBind n))
    check "completed result helper" (run (awaitCompletedResult n))
    if n <> 0 then check "run cold workflow" (runColdAsync n)
    check "asyncResult" (asyncBuilder n && asyncMap n && asyncBind n && asyncDeferred n)
    for b in [-1; 0; 1] do
        check "two bindings" (run (taskSteps n b) && asyncSteps n b)
check "taskResult error" (not (run (taskDropsError -1)))
check "completed result error" (not (run (completedDropsError -1)))
check "asyncResult error" (not (asyncDropsError -1))
for input in [Ok 1; Ok System.Int32.MaxValue; Error "another error"] do
    check "result input" (run (taskInput input) && asyncInput input)

// Observe the failing assertion without terminating the test process.
let checkDeferredAssertion () =
    let mutable failures = 0
    let handler = System.EventHandler<ContractFailedEventArgs>(fun _ args ->
        if args.FailureKind = ContractFailureKind.Assert then
            failures <- failures + 1
            args.SetHandled())
    Contract.ContractFailed.AddHandler handler
    try
        let work = coldAsync 0
        check "cold construction" (failures = 0)
        check "deferred assertion" (Async.RunSynchronously work = Ok 0 && failures = 1)
    finally
        Contract.ContractFailed.RemoveHandler handler

checkDeferredAssertion ()

for name in [null; ""; "Ada"] do
    check "nullable name" (Validation.guardedName name && Validation.nullCases name)
check "null witness" (not (Validation.ignoresNull null))
let form: Validation.Form =
    { F1 = "a"; F2 = "b"; F3 = "c"; F4 = "d"; F5 = "e"; F6 = "f"; F7 = "g"; F8 = "h" }
check "valid form" (Validation.allErrorsOkMeansPresent form && Validation.allErrors form = Ok form)
let missing = { form with F1 = null; F8 = null }
check "both errors" (Validation.collectsBothEnds missing)
match Validation.allErrors missing with
| Error [first; last] -> check "error order" (first.Field = "f1" && last.Field = "f8")
| _ -> failwith "Expected two errors"
