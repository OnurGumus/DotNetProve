#if PROOF
static class Proof
{
    /// <summary>Expand every nested repetition in order, including the surrounding literals.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool FullExpansion(string text)
    {
        Prove.Assume(Prove.EncodedText(text, 30, 300, 100000));
        return Prove.DecodedText(text, new Solution().DecodeString(text));
    }

    /// <summary>Recover both the prefix and the final digit from the new repeat count.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool DecimalPlace(int prefix, char digit)
    {
        Prove.Assume(0 <= prefix && prefix <= 30);
        Prove.Assume('0' <= digit && digit <= '9');
        int n = Solution.AppendDigit(prefix, digit);
        return n / 10 == prefix && n % 10 == digit - '0';
    }

    /// <summary>Each block advances by its full length and preserves every character outside the write.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool AppendBlock(char[] buffer, int start, string block, int k)
    {
        Prove.Assume(0 <= start && start <= buffer.Length && buffer.Length <= 100000);
        Prove.Assume(block.Length <= buffer.Length - start);
        Prove.Assume(0 <= k && k < buffer.Length);
        char old = buffer[k];
        int next = Solution.Append(buffer, start, block);
        return next == start + block.Length &&
            buffer[k] == (start <= k && k < next ? block[k - start] : old);
    }

    /// <summary>Compute the complete frame size without truncating the repeat count or overflowing.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool FrameCapacity(int parent, int size, int times)
    {
        Prove.Assume(0 <= parent && parent <= 100000 && 0 <= size && size <= 100000);
        Prove.Assume(1 <= times && times <= 300);
        int capacity = Solution.Capacity(parent, size, times);
        return capacity == (long)times * size + parent;
    }
}
#endif
