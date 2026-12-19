#nullable enable

// Shift the alphabet, rename every operation and leave one spare slot.
public class PrefixIndex
{
    sealed class Entry
    {
        public readonly Entry?[] Links = new Entry?[11];
        public bool Stored;
    }

    readonly Entry start = new();

    public void Add(string value)
    {
        var p = start;
        foreach (char c in value)
            p = p.Links[c - '0'] ??= new Entry();
        p.Stored = true;
    }

    public void AddWithBranch(string value)
    {
        var p = start;
        foreach (char c in value)
        {
            int index = c - '0';
            if (p.Links[index] == null)
                p.Links[index] = new Entry();
            p = p.Links[index]!;
        }
        p.Stored = true;
    }

    public void ReplaceBranch(string value)
    {
        var p = start;
        foreach (char c in value)
            p = p.Links[c - '0'] = new Entry();
        p.Stored = true;
    }

    Entry? Locate(string key)
    {
        var p = start;
        foreach (char c in key)
        {
            p = p.Links[c - '0'];
            if (p == null) return null;
        }
        return p;
    }

    public bool Has(string key) => Locate(key)?.Stored == true;
    public bool HasPrefix(string key) => Locate(key) != null;
    public bool WrongExact(string key) => Locate(key) != null;

    public void Forget(string value)
    {
        var p = start;
        foreach (char c in value)
            p = p.Links[c - '0'] ??= new Entry();
        p.Stored = false;
    }

    [Prove, NoThrow, NoOverflow]
    static void DigitHistories() => Prove.PrefixSet<PrefixIndex>(
        nameof(Add), nameof(Has), nameof(HasPrefix), '0', '9', 1024);

    [Prove, NoThrow, NoOverflow]
    static void BranchHistories() => Prove.PrefixSet<PrefixIndex>(
        nameof(AddWithBranch), nameof(Has), nameof(HasPrefix), '0', '9', 1024);

    [ProveFails("wrong answer for a proper prefix")]
    static void AcceptsPartialWord() => Prove.PrefixSet<PrefixIndex>(
        nameof(Add), nameof(WrongExact), nameof(HasPrefix), '0', '9', 2);

    [ProveFails("wrong answer for a proper prefix")]
    static void RejectsPartialWord() => Prove.PrefixSet<PrefixIndex>(
        nameof(Add), nameof(Has), nameof(Has), '0', '9', 2);

    [Prove, NoThrow, NoOverflow]
    static void SingleCharacterKeys() => Prove.PrefixSet<PrefixIndex>(
        nameof(Add), nameof(Has), nameof(Has), '0', '9', 1);

    [ProveFails("insert does not preserve exact membership")]
    static void ClearsTerminal() => Prove.PrefixSet<PrefixIndex>(
        nameof(Forget), nameof(Has), nameof(HasPrefix), '0', '9', 32);

    [ProveFails("prefix set: insert")]
    static void LosesSubtree() => Prove.PrefixSet<PrefixIndex>(
        nameof(ReplaceBranch), nameof(Has), nameof(HasPrefix), '0', '9', 2);

    [ProveFails("index out of bounds")]
    static void MissingSlot() => Prove.PrefixSet<PrefixIndex>(
        nameof(Add), nameof(Has), nameof(HasPrefix), '0', 'z', 10);
}
