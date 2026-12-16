using System;

// A matching name and signature in application code have no recovery semantics.
static class Catch
{
    public static Exception Run(Action body) => null;

    [NoThrow]
    static void Namesake() => Run(null);
}
