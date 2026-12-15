#r "Specs.dll"
open Expenses

// Re-run the actual F# functions with the solver's unsigned witnesses.
for triple in fsi.CommandLineArgs |> Array.skip 1 do
    match triple.Split(',') |> Array.map uint64 with
    | [| a; b; c |] when a <> b && a <> c && b <> c ->
        let commands = [ Submit a; Reject b; Reopen c; Approve a ]
        let result = List.fold broken (start ()) commands
        if result.Status <> Approved || result.Requester <> a || result.Approver <> a ||
           not result.Reopened || result.Reviewer <> c then failwith "invalid self-approval witness"
        let correct = List.fold apply (initial ()) commands
        if correct.Status = Approved then failwith "unexpected approval"
    | _ -> failwith "expected three distinct identities"
