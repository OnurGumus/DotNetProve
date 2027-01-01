module DotNetProve.Core.TimeUnits

open System

let private (|Suffix|_|) (ending: string) (op: string) =
    op.EndsWith(ending, StringComparison.Ordinal)

// Called on the operation name after selecting an overload. FromSeconds,
// AddSeconds and the second component getters all use ticks per second.
let TicksPer op =
    match op with
    | Suffix "Days" -> TimeSpan.TicksPerDay
    | Suffix "Hours" | Suffix "Hour" -> TimeSpan.TicksPerHour
    | Suffix "Minutes" | Suffix "Minute" -> TimeSpan.TicksPerMinute
    | Suffix "Milliseconds" | Suffix "Millisecond" -> TimeSpan.TicksPerMillisecond
    | _ -> TimeSpan.TicksPerSecond
