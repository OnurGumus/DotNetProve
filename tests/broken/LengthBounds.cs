public static class LengthBounds
{
    [Prove]
    public static bool NegativeBound(int[] a)
    {
        Prove.Assume(a != null);
        Prove.UpTo(a.Length, 2);
        Prove.UpTo(a.Length, -1);
        return false;
    }

    [Prove]
    public static bool EmptyStillChecked(int[] a)
    {
        Prove.Assume(a != null);
        Prove.UpTo(a.Length, 0);
        return false;
    }
}
