// Only a matching expectation can turn a refutation into a passing test.
// An empty alternative is never a wildcard.
static class Reasons
{
    [ProveFails("overflows|")] public static bool Trailing() => false;
    [ProveFails("")] public static bool Empty() => false;
    [ProveFails(" | ")] public static bool Blank() => false;
    [ProveFails("overflows | returns false")] public static bool Spaced() => false;
    [ProveFails("returns false|")] public static bool Matched() => false;
    [ProveFails] public static bool AnyFailure() => false;
    [ProveFails("returns false|")] public static bool TwoFailures(int n) => 1 / n == 1;
    [ProveFails("returns false | divides by zero")] public static bool BothReasons(int n) => 1 / n == 1;
    [ProveFails] public static bool EitherFailure(int n) => 1 / n == 1;

    // Each method returns true whenever it returns at all.
    [ProveFails("divides by zero")]
    public static bool OnlyThrows(int n)
    {
        Prove.Assume(n == 0 || n == 1);
        return 1 / n == 1;
    }

    [ProveFails("divides MinValue by -1")]
    public static bool OnlyOverflows(int n)
    {
        Prove.Assume(n == -1 || n == 1);
        return int.MinValue / n == int.MinValue && n == 1;
    }

    // Displayed data must not change either the reason or the solver verdict.
    [ProveFails("returns false")]
    public static bool MisleadingInput(string text, int n)
    {
        Prove.Assume(text == "returns false");
        return 1 / n == 1;
    }

    [ProveFails("returns false")] public static bool LiteralUnknown(string text) => text != "z3 says unknown";
    [ProveFails("LocationOnly")] public static bool LocationOnly() => false;
    [ProveFails("n = 5")] public static bool NamedInput(int n) => n != 5;
    [ProveFails("n = 5")] public static bool PartialInput(int n) => n != 50;

    [ProveFails("skipped: skipped")]
    public static unsafe bool PrefixOnly()
    {
        int value = 0;
        return (nuint)(&value) == 0;
    }

    [ProveFails("skipped: native stack address")]
    public static unsafe bool SkipReason()
    {
        int value = 0;
        return (nuint)(&value) == 0;
    }
}

// The F# annotation and locally declared attributes can have a real
// parameterless constructor. No reason is different from an empty reason.
namespace Parameterless
{
    sealed class ProveFailsAttribute : System.Attribute
    {
        public string Note { get; set; }
    }

    static class Specs
    {
        [ProveFails] public static bool Omitted() => false;
        [ProveFails(Note = "not a reason")] public static bool NamedOnly() => false;
    }
}
