module LeetCode.DecodeString.Proof

open System.Linq
open System

/// Every transition of the public balanced scan preserves the decoded prefix and pending count.
[<Prove; NoThrow; NoOverflow>]
let EveryEncoding (text: string) (count: int) (parent: string) (times: int) (c: char) =
    Prove.Assume(text.Length <= 100000 && 0 <= count && count <= 300)
    Prove.Assume(('0' <= c && c <= '9') || ('a' <= c && c <= 'z') || c = '[' || c = ']')
    Prove.Assume(c < '0' || c > '9' || 10 * count + (int c - int '0') <= 300)
    Prove.Assume(c <> ']' || (1 <= times && times <= 300))
    Prove.Assume(c <> ']' || int64 parent.Length + int64 times * int64 text.Length <= 100000L)
    let result, pending =
        Prove.FrameStep<Solution>(text, count, parent, times, c, "DecodeString", 30, '[', ']')
    if c = '[' then result = "" && pending = 0
    elif c = ']' then result = parent + String.Concat(Enumerable.Repeat(text, times)) && pending = 0
    elif c >= 'a' then result = text + Char.ToString(c) && pending = count
    else result = text && pending = 10 * count + (int c - int '0')

/// Recover both the prefix and the final digit from the new repeat count.
[<Prove; NoThrow; NoOverflow>]
let DecimalPlace (prefix: int) (digit: char) =
    Prove.Assume(0 <= prefix && prefix <= 30)
    Prove.Assume('0' <= digit && digit <= '9')
    let n = Solution.AppendDigit(prefix, digit)
    n / 10 = prefix && n % 10 = int digit - int '0'

/// Each block advances by its full length and preserves every character outside the write.
[<Prove; NoThrow; NoOverflow>]
let AppendBlock (buffer: char[]) (start: int) (block: string) (k: int) =
    Prove.Assume(0 <= start && start <= buffer.Length && buffer.Length <= 100000)
    Prove.Assume(block.Length <= buffer.Length - start)
    Prove.Assume(0 <= k && k < buffer.Length)
    let old = buffer[k]
    let next = Solution.Append(buffer, start, block)
    next = start + block.Length &&
        buffer[k] = (if start <= k && k < next then block[k - start] else old)

/// Closing a frame preserves the parent and appends every copy in order.
[<Prove; NoThrow; NoOverflow>]
let ExpandFrame (parent: string) (child: string) (times: int) =
    Prove.Assume(1 <= times && times <= 300)
    Prove.Assume(int64 parent.Length + int64 times * int64 child.Length <= 100000L)
    let result = Solution.Close(parent, child, times)
    result = parent + String.Concat(Enumerable.Repeat(child, times))

/// Exercise nested and adjacent frames with arbitrary lowercase payloads.
[<Prove; NoThrow; NoOverflow>]
let NestedBlocks (x: char) (y: char) =
    Prove.Assume('a' <= x && x <= 'z' && 'a' <= y && y <= 'z')
    let a = Char.ToString(x)
    let b = Char.ToString(y)
    let opening = String.Concat("2[", a, "3[", b)
    let input = opening + "]]2[z]"
    let part = String.Concat(a, b, b, b)
    Solution().DecodeString(input) = part + part + "zz"

/// Every legal count expands a two-character block, including counts with zero digits.
[<Prove; NoThrow; NoOverflow>]
let DecimalBlock (n: int) =
    Prove.Assume(1 <= n && n <= 300)
    let expected = String.Concat(Enumerable.Repeat("ab", n))
    let ones = Char.ToString(char (int '0' + n % 10))
    if n < 10 then Solution().DecodeString(ones + "[ab]") = expected
    else
        let tens = Char.ToString(char (int '0' + n / 10 % 10))
        if n < 100 then Solution().DecodeString(tens + ones + "[ab]") = expected
        else
            let hundreds = Char.ToString(char (int '0' + n / 100))
            Solution().DecodeString(hundreds + tens + ones + "[ab]") = expected

/// Compute the complete frame size without truncating the repeat count or overflowing.
[<Prove; NoThrow; NoOverflow>]
let FrameCapacity (parent: int) (size: int) (times: int) =
    Prove.Assume(0 <= parent && parent <= 100000 && 0 <= size && size <= 100000)
    Prove.Assume(1 <= times && times <= 300)
    let capacity = Solution.Capacity(parent, size, times)
    int64 capacity = int64 times * int64 size + int64 parent
