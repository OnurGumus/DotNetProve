module ListFolds

[<Prove>]
let listPayments (balance: int) (payments: int list) =
    Prove.Assume(balance >= 0)
    payments |> List.fold (fun left p -> if p > 0 && p <= left then left - p else left) balance >= 0

[<Prove>]
let listCredits (xs: int list) =
    Prove.Assume(List.forall (fun x -> x >= 0) xs)
    List.fold (fun total x -> Checked.(+) total (int64 x)) 0L xs >= 0L

[<Prove>]
let listLimit (limit: int) (xs: int list) =
    List.fold (fun n p -> if p > limit then Checked.(+) n 1 else n) 0 xs <= xs.Length

[<Prove>]
let listOrder () = List.fold (fun n x -> n * 10 + x) 1 [2; 3] = 123

[<Prove>]
let listCount (xs: int list) =
    List.fold (fun n _ -> Checked.(+) n 1) 0 xs = xs.Length

[<Prove>]
let listEmptySeed (xs: int list) (seed: int) =
    Prove.Assume(xs.IsEmpty)
    List.fold (fun n x -> n / x) seed xs = seed

[<Prove>]
let listValidated (xs: int list) =
    Prove.Assume(List.forall (fun x -> x >= 0) xs)
    List.fold (fun valid x -> valid && x >= 0) true xs

[<Prove>]
let filteredCredits (payments: int list) =
    payments |> List.filter (fun p -> p > 0)
             |> List.fold (fun total p -> Checked.(+) total (int64 p)) 0L >= 0L

[<Prove>]
let filteredRates () =
    [2; 0; 5] |> List.filter (fun x -> x <> 0)
              |> List.fold (fun n x -> n + 10 / x) 0 = 7

[<Prove>]
let reversedDigits () =
    List.fold (fun n x -> n * 10 + x) 1 (List.rev [2; 3]) = 132

[<ProveFails("returns false")>]
let listOverdraft () = List.fold (fun left p -> left - p) 10 [4; 7] >= 0

[<ProveFails("skipped: fold invariant inconclusive")>]
let listFirstStep (xs: int list) =
    List.fold (fun n x -> if n = 0 && x > 0 then 1 else -n) 0 xs >= 0
