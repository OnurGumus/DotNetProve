module LeetCode.DecodeString.Proof

open System

/// Expand every nested repetition in order, including the surrounding literals.
[<Prove; NoThrow; NoOverflow>]
let FullExpansion (text: string) =
    Prove.Assume(Prove.EncodedText(text, 30, 300, 100000))
    Prove.DecodedText(text, Solution().DecodeString(text))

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

/// Compute the complete frame size without truncating the repeat count or overflowing.
[<Prove; NoThrow; NoOverflow>]
let FrameCapacity (parent: int) (size: int) (times: int) =
    Prove.Assume(0 <= parent && parent <= 100000 && 0 <= size && size <= 100000)
    Prove.Assume(1 <= times && times <= 300)
    let capacity = Solution.Capacity(parent, size, times)
    int64 capacity = int64 times * int64 size + int64 parent
