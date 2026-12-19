// Run the reported histories against the compiled transition functions.
open Choices

let rejects name result =
    if result then failwith $"Expected a counterexample to {name}"

rejects "missesOne" (Local.missesOne (Local.apply Local.Waiting (Local.Send 1)))

let zero : Payments.Payment = { Amount = 0 }
let command : Payments.Command = Choice1Of2 (Choice1Of2 zero)
rejects "acceptsZero" (Payments.acceptsZero (Payments.broken (Payments.initial ()) command))

let repeat : Repeated.Message = Choice1Of2 7
let before = Repeated.keep (Repeated.initial ()) repeat
rejects "cannotRepeat" (Repeated.cannotRepeat before repeat (Repeated.keep before repeat))
let distinct : Repeated.Message = Choice1Of2 7
if not (Repeated.cannotRepeat before distinct (Repeated.keep before distinct)) then
    failwith "Two separately allocated commands should pass"

rejects "alreadyStarted" (Boundaries.alreadyStarted (Boundaries.initial ()))
rejects "invalidPayload" (Boundaries.invalidPayload (Boundaries.invalid (Boundaries.initial ()) Boundaries.Start))
match Boundaries.invalidNested (Boundaries.startNested ()) Boundaries.Start with
| Choice1Of2 x when obj.ReferenceEquals(x, null) -> ()
| _ -> failwith "Expected the transition to return a null inner choice"
