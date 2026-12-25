static class ReferenceAssemblyInputs
{
    static void BorrowShape([Borrowed] Shape shape) { }
    [ProveFails("returns false")] static bool ShapeNull(Shape? s) => s is null;
    [ProveFails("returns false")] static bool ShapeNonNull(Shape s, int k) => k != 3;
    [ProveFails("returns false")] static bool FriendNull(Item? item) => item is null;
    [ProveFails("returns false")] static bool FriendNonNull(Item item, int k) => k != 3;
}

// Only the consumer opts in to verification. RefBase.dll has method bodies,
// unlike the reference-only RefTypes.dll used above.
static class GuardedLibraryCalls
{
    [Prove]
    static void ValidNames(string? source, string? destination)
    {
        if (!string.IsNullOrEmpty(source) && !string.IsNullOrEmpty(destination))
            PathNames.SameInitial(source, destination);
    }

    [ProveFails("breaks the Requires of PathNames::SameInitial")]
    static void MissingName() => PathNames.SameInitial("source", "");
}
