module FilteredScans

// Some compilers emit a loop over the selected list, others call a
// delegate. Both forms must report only the second element's overflow.
[<ProveFails("overflows (checked conversion)")>]
let overflowAfterMatch () =
    [0; -1; 256]
    |> List.filter (fun x -> x >= 0)
    |> List.forall (fun x -> Checked.byte x = 0uy)

[<ProveFails("overflows (checked conversion)")>]
let overflowAfterMiss () =
    [1; -1; 256]
    |> List.filter (fun x -> x >= 0)
    |> List.exists (fun x -> Checked.byte x = 0uy)

[<ProveFails("returns false")>]
let stopBeforeOverflow () =
    [1; -1; 256]
    |> List.filter (fun x -> x >= 0)
    |> List.forall (fun x -> Checked.byte x = 0uy)

[<ProveFails("overflows (checked conversion)")>]
let overflowNative () =
    [0L; -1L] |> List.filter (fun x -> x <> 0L) |> List.exists (fun x -> Checked.unativeint x = 1un)

[<Prove>]
let unsignedNative () =
    [0L; 65537L] |> List.filter (fun x -> x <> 0L) |> List.exists (fun x -> unativeint x = 65537un)

[<Prove>]
let signedNative () =
    [0L; -1L] |> List.filter (fun x -> x <> 0L) |> List.forall (fun x -> nativeint x = -1n)

[<ProveFails("returns false")>]
let wrongNative () =
    [0L; -1L] |> List.filter (fun x -> x <> 0L) |> List.exists (fun x -> nativeint x = 1n)
