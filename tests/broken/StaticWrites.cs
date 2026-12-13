using System.Diagnostics.Contracts;

static class OutsideState
{
    public static int Value;
}

[Pure]
static class ForeignInitialization
{
    static ForeignInitialization() => OutsideState.Value = 4;
}
