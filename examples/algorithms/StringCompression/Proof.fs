module LeetCode.StringCompression.Proof

open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

/// One symbol plus the digits of the count, except for a single occurrence.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private width n =
    if n = 1 then 1
    elif n < 10 then 2
    elif n < 100 then 3
    elif n < 1000 then 4
    else 5

/// Count decimal places from the right, independently of the left-to-right writes.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private expected (chars: char[]) a b position =
    let distance = width (b-a) - position
    let place = if distance = 1 then 1 elif distance = 2 then 10 elif distance = 3 then 100 else 1000
    if position = 0 then chars[a] else char (int '0' + (b-a) / place % 10)

/// Count only completed runs before the chosen boundary.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let private size (chars: char[]) stop =
    let mutable used = 0
    let mutable start = 0
    let mutable i = 0
    while i < stop do
        if i + 1 = chars.Length || chars[i] <> chars[i+1] then
            used <- used + width (i-start+1)
            start <- i + 1
        i <- i + 1
    used

/// The output interval of any maximal run starts where the previous one ended.
[<Prove; NoThrow; NoOverflow>]
let EveryRun (chars: char[]) (a: int) (b: int) (position: int) =
    Prove.Assume(1 <= chars.Length && chars.Length <= 2000)
    Prove.Assume(0 <= a && a < b && b <= chars.Length)
    Prove.Assume(a = 0 || chars[a-1] <> chars[a])
    Prove.Assume(b = chars.Length || chars[b] <> chars[a])
    Prove.Assume(Contract.ForAll(a, b, fun i -> chars[i] = chars[a]))
    Prove.Assume(0 <= position && position < width (b-a))
    let symbol = expected chars a b position
    let offset = size chars a
    let next = size chars b
    let length = size chars chars.Length
    let used = Solution().Compress(chars)
    used = length && used <= chars.Length && 0 <= offset &&
    next = offset + width (b-a) && next <= used && chars[offset+position] = symbol
