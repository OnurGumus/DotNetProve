static class ZeroArrayLimits
{
    // ZeroCore inputs keep the full nonnegative Int32 range. Fresh
    // allocations still have the prover's conservative CLR count check.
    [ProveFails("makes an array longer than Array.MaxLength")]
    static bool CopyLength(byte[] a) => a == null || new byte[a.Length].Length == a.Length;

    [Prove]
    static bool CopyBoundedLength(byte[] a) =>
        a == null || a.Length > 0x7fffffc7 || new byte[a.Length].Length == a.Length;

    [ProveFails("returns false")]
    static bool RejectLongInput(byte[] a) => a == null || a.Length != 0x7fffffff;
}

static class NativeHandlers
{
    [ProveFails("skipped: native Zero does not run catch handlers")]
    static bool CannotRecover(int n)
    {
        try { _ = 1 / n; return true; }
        catch { return true; }
    }
}
