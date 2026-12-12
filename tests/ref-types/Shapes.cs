// The reference assembly omits the only concrete implementation.
public abstract class Shape
{
    internal Shape() { }
    // Some compilers retain internal types even with /refonly. Make the
    // reduced API surface explicit so this fixture exercises the omission.
#if REFERENCE_ASSEMBLY
    public static Shape Create() => throw null;
#else
    public static Shape Create() => new Circle();
#endif
}

#if !REFERENCE_ASSEMBLY
internal sealed class Circle : Shape { }
internal sealed class HiddenItem : Item { }
#endif
