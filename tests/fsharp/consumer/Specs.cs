// The same F# record layout can have different annotations in C#.
static class Consumer
{
    [Prove]
    static bool Required(Nullable.Named<string> r) => r.Name.Length >= 0;

    [ProveFails("returns false")]
    static bool Optional(Nullable.Named<string?> r) => r.Name != null;
}

class Base(Nullable.Named<string?> item)
{
    public Nullable.Named<string?> Item = item;
}

sealed class Derived(Nullable.Named<string?> original, Nullable.Named<string> item) : Base(original)
{
    public new Nullable.Named<string> Item = item;

    [ProveFails("returns false")]
    static bool BaseMayBeNull(Derived d) => ((Base)d).Item.Name != null;

    [Prove]
    static bool DerivedRequired(Derived d) => d.Item.Name.Length >= 0;
}
