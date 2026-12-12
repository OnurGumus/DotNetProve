static class ReferenceAssemblyInputs
{
    [ProveFails("returns false")] static bool ShapeNull(Shape? s) => s is null;
    [ProveFails("returns false")] static bool ShapeNonNull(Shape s, int k) => k != 3;
    [ProveFails("returns false")] static bool FriendNull(Item? item) => item is null;
    [ProveFails("returns false")] static bool FriendNonNull(Item item, int k) => k != 3;
}
