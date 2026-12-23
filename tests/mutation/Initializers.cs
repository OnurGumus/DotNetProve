#nullable enable
using System.Diagnostics.Contracts;

sealed record Label(string Text);
sealed record BrokenLabel(string Text)
{
    public BrokenLabel() : this((string)null!) { }
}

static class Initializers
{
    static int RecordLength(Label label)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return label.Text.Length;
    }

    [Prove] static bool ReadLabel(Label label) => RecordLength(label) >= 0;

    static int BrokenLength(BrokenLabel label)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return label.Text.Length;
    }

    [Prove] static bool ReadBrokenLabel(BrokenLabel label) => BrokenLength(label) >= 0;
}

sealed class GeneratedLabel
{
    public string Text;
    public GeneratedLabel(int n) => Text = Name(n)!;

    static string? Name(int n)
    {
        Contract.Ensures(Contract.Result<string?>() != null);
        Contract.Ensures(n != 0 || Contract.Result<string?>() == "zero");
        return n == 0 ? "zero" : "other";
    }

    [Prove]
    static bool UsesLabel(GeneratedLabel label, int n)
    {
        _ = Name(n);
        return label.Text.Length >= 0;
    }
}
