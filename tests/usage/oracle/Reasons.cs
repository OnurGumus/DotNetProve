// All these claims are false. Only a matching expectation can turn the
// refutation into a passing test. An empty alternative is never a wildcard.
static class Reasons
{
    [ProveFails("overflows|")] public static bool Trailing() => false;
    [ProveFails("")] public static bool Empty() => false;
    [ProveFails(" | ")] public static bool Blank() => false;
    [ProveFails("overflows | returns false")] public static bool Spaced() => false;
    [ProveFails("returns false|")] public static bool Matched() => false;
    [ProveFails] public static bool AnyFailure() => false;
    [ProveFails("returns false|")] public static bool TwoFailures(int n) => 1 / n == 1;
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
