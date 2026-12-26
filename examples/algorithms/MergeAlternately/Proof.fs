module LeetCode.MergeAlternately.Proof

/// Once either word runs out, subtract its length to find the other word's index.
let private expected (a: string) (b: string) k =
    if k >= 2 * a.Length then b[k-a.Length]
    elif k >= 2 * b.Length then a[k-b.Length]
    elif k &&& 1 = 0 then a[k >>> 1]
    else b[k >>> 1]

/// Check the buffer independently of the string constructor.
[<Prove; NoThrow; NoOverflow>]
let Buffer (a: string) (b: string) (k: int) =
    Prove.Assume(1 <= a.Length && a.Length <= 100)
    Prove.Assume(1 <= b.Length && b.Length <= 100)
    Prove.Assume(0 <= k && k < a.Length + b.Length)
    let output = Solution.Interleave(a, b)
    output.Length = a.Length + b.Length && output[k] = expected a b k

/// The same position rule must survive construction of the immutable result.
[<Prove; NoThrow; NoOverflow>]
let MergedString (a: string) (b: string) (k: int) =
    Prove.Assume(1 <= a.Length && a.Length <= 100)
    Prove.Assume(1 <= b.Length && b.Length <= 100)
    Prove.Assume(0 <= k && k < a.Length + b.Length)
    let output = Solution().MergeAlternately(a, b)
    output.Length = a.Length + b.Length && output[k] = expected a b k
