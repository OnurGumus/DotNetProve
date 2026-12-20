// Matching names alone do not make an application-defined type a Zero scope.
public static class Temporary
{
    public ref struct Scope
    {
        public void Dispose() { }
    }
    public static Scope Open() => default;

    public static int Count(string text) => text.Length;

    [NoEscape]
    static int LookalikeScope()
    {
        using var round = Open();
        return new int[4].Length;
    }
}

static class UserHelpers
{
    [NoEscape]
    static int OrdinaryTemporaryHelper(Arena arena)
    {
        using var scope = arena.OpenObjectScope();
        return Temporary.Count(new string('x', 3));
    }
}
