#if PROOF
static class Proof
{
    /// <summary>Every transition of the public balanced scan preserves the decoded prefix and pending count.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool EveryEncoding(string text, int count, string parent, int times, char c)
    {
        Prove.Assume(text.Length <= 100000 && 0 <= count && count <= 300);
        Prove.Assume('0' <= c && c <= '9' || 'a' <= c && c <= 'z' || c == '[' || c == ']');
        Prove.Assume(c < '0' || c > '9' || 10 * count + (c - '0') <= 300);
        Prove.Assume(c != ']' || 1 <= times && times <= 300);
        Prove.Assume(c != ']' || parent.Length + (long)times * text.Length <= 100000);
        var next = Prove.FrameStep<Solution>(text, count, parent, times, c,
            nameof(Solution.DecodeString), 30, '[', ']');
        if (c == '[') return next.Item1 == "" && next.Item2 == 0;
        if (c == ']') return next.Item1 == parent + string.Concat(Enumerable.Repeat(text, times)) && next.Item2 == 0;
        if (c >= 'a') return next.Item1 == text + char.ToString(c) && next.Item2 == count;
        return next.Item1 == text && next.Item2 == 10 * count + (c - '0');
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

    /// <summary>Closing a frame preserves the parent and appends every copy in order.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool ExpandFrame(string parent, string child, int times)
    {
        Prove.Assume(1 <= times && times <= 300);
        Prove.Assume(parent.Length + (long)times * child.Length <= 100000);
        string result = Solution.Close(parent, child, times);
        return result == parent + string.Concat(Enumerable.Repeat(child, times));
    }

    /// <summary>Exercise nested and adjacent frames with arbitrary lowercase payloads.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool NestedBlocks(char x, char y)
    {
        Prove.Assume('a' <= x && x <= 'z' && 'a' <= y && y <= 'z');
        var a = char.ToString(x);
        var b = char.ToString(y);
        var opening = string.Concat("2[", a, "3[", b);
        var input = opening + "]]2[z]";
        var part = string.Concat(a, b, b, b);
        return new Solution().DecodeString(input) == part + part + "zz";
    }

    /// <summary>Every legal count expands a two-character block, including counts with zero digits.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool DecimalBlock(int n)
    {
        Prove.Assume(1 <= n && n <= 300);
        string expected = string.Concat(Enumerable.Repeat("ab", n));
        string ones = char.ToString((char)('0' + n % 10));
        if (n < 10) return new Solution().DecodeString(ones + "[ab]") == expected;
        string tens = char.ToString((char)('0' + n / 10 % 10));
        if (n < 100) return new Solution().DecodeString(tens + ones + "[ab]") == expected;
        string hundreds = char.ToString((char)('0' + n / 100));
        return new Solution().DecodeString(hundreds + tens + ones + "[ab]") == expected;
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
