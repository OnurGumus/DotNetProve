module Specs

type Ticket = { Seat: string; Price: int }
type Payment = Cash of int | Card of string * int

let raise (t: Ticket) = { t with Price = if t.Price < 1000 then t.Price + 1 else t.Price }
let paid payment = match payment with Cash n | Card (_, n) -> n

[<Prove>]
let first (t: Ticket) = (raise t).Price >= t.Price

[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let square (n: int) = n * n

// check.py passes a solver that never answers a question with this constant.
[<Prove>]
let stuck (n: int) = square n <> 271828183 && square (n + 1) <> 271828183

[<Prove>]
let last (n: int) = paid (Cash n) <> 314159265 || paid (Card ("a", n)) > 0

[<ProveFails>]
let wrong (n: int) = n <> 5
