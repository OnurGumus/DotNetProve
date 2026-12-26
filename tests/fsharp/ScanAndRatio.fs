module ScanAndRatio

let scaled (n: int64) (d: int64) (t: int) = (float n / float d) * 100.0 <= float t
let above (n: int64) (d: int64) (t: int) = float n / float d > float t / 100.0

[<Prove>]
let scaleOrder (a: int64) (b: int64) (d: int64) t =
    Prove.Assume(d > 0L && a <= b)
    not (scaled b d t) || scaled a d t

[<Prove>]
let scaleAgreement (n: int64) (d: int64) t =
    Prove.Assume(1L <= d && d <= 8192L && t >= 60 && t <= 100)
    scaled n d t = not (above n d t)

// Rounding the quotient, then multiplying, puts 55/100 above 55.
[<ProveFails("returns false")>]
let scaleRoundoff n d t =
    Prove.Assume(n = 55L && d = 100L && t = 55)
    scaled n d t = not (above n d t)

[<ProveFails("returns false")>]
let scaleNegativeDivisor a b d t =
    Prove.Assume(a = -1L && b = 0L && d = -1L && t = 50)
    not (scaled b d t) || scaled a d t

[<ProveFails("returns false")>]
let scaleZeroDivisor n d t =
    Prove.Assume(n = 0L && d = 0L && t = 75)
    scaled n d t = not (above n d t)

// The two sides use different scales.
[<ProveFails("returns false")>]
let scaleMismatch n d t =
    Prove.Assume(n = 3L && d = 4L && t = 75)
    scaled n d t = not (float n / float d > float t / 200.0)

[<Struct>]
type Window = { Low: int64; High: int64 }
type Status = { Enabled: bool; Extra: int option }
type Entry = { Window: Window; Status: Status }

let inWindow (x: int64) (e: Entry) = x >= e.Window.Low && x < e.Window.High

let available (x: int64) (entries: Entry list) =
    let rec loop rest =
        match rest with
        | [] -> false
        | e :: tail ->
            if e.Status.Enabled && x < e.Window.High && e.Window.Low <= x then true
            else loop tail
    loop entries

[<Prove>]
let scanAllEnabled (entries: Entry list) x =
    Prove.Assume(List.forall (fun e -> e.Status.Enabled && e.Status.Extra.IsNone) entries)
    available x entries = List.exists (inWindow x) entries

[<Prove>]
let scanBound (entries: Entry list) x =
    List.forall (fun e -> e.Window.Low <= x && x < e.Window.High) entries =
        not (List.exists (fun e -> x < e.Window.Low || e.Window.High <= x) entries)

[<ProveFails("returns false")>]
let scanMissingGuard (entries: Entry list) x =
    Prove.Assume(entries.Length = 1 && x = 1L)
    let first = entries.Head
    Prove.Assume(first.Window.Low = 0L && first.Window.High = 2L && first.Status.Extra.IsNone)
    available x entries = List.exists (inWindow x) entries

// A loop-carried argument changes. Replacing this by a fixed predicate
// over the original heads would be unsound.
let moving (x: int64) (entries: Entry list) =
    let rec loop y rest =
        match rest with
        | [] -> false
        | e :: tail ->
            if e.Window.Low <= y && y < e.Window.High then true
            else loop (y + 1L) tail
    loop x entries

[<ProveFails("returns false")>]
let scanMoving (entries: Entry list) x =
    Prove.Assume(entries.Length = 2 && x = 0L)
    Prove.Assume(List.forall (fun e -> e.Window.Low = 1L && e.Window.High = 2L) entries)
    moving x entries = List.exists (inWindow x) entries

// A ratio in a tuple key can be followed by a tie-breaker.
let private key (n: int64) (d: int64) (tag: int) = float n / float d, tag

[<Prove>]
let ratioKeys (a: int) (b: int) (d: int64) (e: int64) =
    Prove.Assume((d = 1L || d = 2L) && (e = 4L || e = 2147483648L))
    let x, y = int64 a, int64 b
    (key x d 1 > key y e 0) = (x * e >= y * d)

[<Prove>]
let ratioKeyTie (n: int) (d: int) =
    Prove.Assume(d = 1 || d = 2)
    let a = float n / float d, 1
    let b = float n / float d, 2
    a < b && a <> b

[<ProveFails("returns false")>]
let ratioKeyWrong (n: int64) (d: int64) =
    Prove.Assume(n = -2L && d = 2L)
    key n d 0 >= key n (d + d) 1

// The two fractions round to the same Double. An integer comparison
// would give the first one a lead of one in the cross products.
[<ProveFails("returns false")>]
let ratioKeyRounded (n: int64) =
    Prove.Assume((n = 1073741824L))
    key (n - 1L) n 0 > key (n - 2L) (n - 1L) 1

[<ProveFails("returns false")>]
let ratioKeyConversion (n: int64) (d: int64) =
    Prove.Assume(n = 9007199254740992L && d = 2L)
    key (n + 1L) d 0 > key n d 1

[<ProveFails("returns false")>]
let ratioKeyZero (n: int64) =
    Prove.Assume((n = 0L))
    key n n 1 = key n n 1

[<ProveFails("returns false")>]
let ratioKeyNegative (n: int64) (d: int64) =
    Prove.Assume(n = 3L && d = -2L)
    key n d 0 > key n (-d) 1

[<ProveFails("returns false")>]
let ratioKeyWideProduct (n: int64) (d: int64) =
    Prove.Assume(n = 1073741824L && d = 8589934592L)
    key n (d / 2L) 0 < key n d 1

[<Prove>]
let ratioWinner (a: int) (b: int) (keep: bool) =
    let rows = [ if keep then yield 1
                 yield 2 ]
    let score i =
        let n = if i = 1 then a else b
        key (int64 n) (int64 i) i
    let winner = List.maxBy score rows
    winner = (if keep && 2L * int64 a > int64 b then 1 else 2)
