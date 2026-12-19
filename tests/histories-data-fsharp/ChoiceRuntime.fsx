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

let inner : Choice<int,unit> = Choice1Of2 32
let first : SharedInner.Message = Choice1Of2 inner
let second : SharedInner.Message = Choice1Of2 inner
let separate : SharedInner.Message = Choice1Of2 (Choice1Of2 32)
let prior = SharedInner.keep (SharedInner.initial ()) first
let independent cmd = SharedInner.independentMessages prior cmd (SharedInner.keep prior cmd)
rejects "independentMessages" (independent second)
if not (independent first && independent separate) then
    failwith "Only distinct commands sharing an inner choice should fail"

let submit code =
    let payment : Construction.Payment = { Code = code }
    Construction.apply Construction.Empty (Choice1Of2 payment)

let defaultState = submit Unchecked.defaultof<Construction.Code>
let constructedState = submit (Construction.Code 9)
rejects "missesDefault" (Construction.missesDefault defaultState)
rejects "missesConstructed" (Construction.missesConstructed constructedState)
if not (Construction.impossibleCode defaultState && Construction.impossibleCode constructedState) then
    failwith "Neither construction path should produce code 9"

for flag in [false; true] do
    let payload : Flags.Payload = { Amount = 0; Flag = flag }
    if not (Flags.validFlag (Flags.apply Flags.Ready (Choice1Of2 payload))) then
        failwith "A Boolean flag cannot be true and unequal to true"
