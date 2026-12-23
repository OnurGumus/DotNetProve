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
