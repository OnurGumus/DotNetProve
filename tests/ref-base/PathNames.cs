// An ordinary library built without CONTRACTS_FULL or proof annotations.
public static class PathNames
{
    public static bool SameInitial(string source, string destination)
    {
        System.ArgumentException.ThrowIfNullOrEmpty(source);
        System.ArgumentException.ThrowIfNullOrEmpty(destination);
        return source[0] == destination[0];
    }
}
