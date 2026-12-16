// All three bodies share one discovery filter. Only the two width-dependent
// ones can fail, and neither has a common precondition edit at both widths.
static class Guarded
{
    public static void DivideByInput(int divisor)
    {
        if (divisor == 0) return;
        _ = 1 / divisor;
    }
}

static class FailsOn32
{
    public static unsafe void DivideByInput(int divisor)
    {
        if (sizeof(nint) == 4 || divisor != 0)
            _ = 1 / divisor;
    }
}

static class FailsOn64
{
    public static unsafe void DivideByInput(int divisor)
    {
        if (sizeof(nint) == 8 || divisor != 0)
            _ = 1 / divisor;
    }
}
