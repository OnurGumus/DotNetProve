// F# dispatches to the user-defined String.Equals through Choice equality.
let item x = Choice1Of2 { Value = x }
try
    ChoiceAmbiguity.compareChoices (item 42) (item 1) |> ignore
    failwith "Expected equality to throw"
with ex when ex.Message = "custom equality" -> ()
