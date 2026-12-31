// The same F# record layout can have different annotations in C#.
static class Consumer
{
    [Prove]
    static bool Required(Nullable.Named<string> r) => r.Name.Length >= 0;

    [ProveFails("returns false")]
    static bool Optional(Nullable.Named<string?> r) => r.Name != null;
}
