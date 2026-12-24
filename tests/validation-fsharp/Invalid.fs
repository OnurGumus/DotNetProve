module Invalid
open System

let private invalidDate = DateTimeOffset(2025, 2, 29, 0, 0, 0, TimeSpan.Zero)

[<ProveFails("skipped: the static constructor of <StartupCode$Validation>.$Invalid (invalid arguments")>]
let invalidDateIsRejected () = invalidDate.Year = 2025
