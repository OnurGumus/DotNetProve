module Times
open System

let private skewTicks = 5L * TimeSpan.TicksPerMinute
let private skew = TimeSpan(0, 5, 0)
let private epoch = DateTimeOffset(2000, 1, 1, 0, 0, 0, TimeSpan.Zero)

[<Prove>]
let readsInt64 (n: int64) = n > skewTicks || n <= 3000000000L
[<Prove>]
let readsTimeSpan (n: TimeSpan) = n > skew || n.Ticks <= 3000000000L
[<Prove>]
let readsEpoch () = epoch.Year = 2000

[<ProveFails("returns false")>]
let skewIsNotZero () = skew = TimeSpan.Zero

[<Prove>]
let atEpoch (a: DateTimeOffset) =
    a < epoch || a.UtcTicks >= 630822816000000000L

[<Prove>]
let optionalDay (d: DateOnly option) = d >= None && (d = None || d > None)
