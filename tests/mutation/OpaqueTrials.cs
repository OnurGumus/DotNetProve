#nullable enable
using System.Diagnostics.Contracts;

static class OpaqueTrials
{
    [OpaqueDeterministic] static int Hash(int n) => n * 31;

    sealed class Item
    {
        public string Label;
        public Item(int id) => Label = Hash(id) > 0 ? "a" : "b";
    }

    static int LabelLength(Item item)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        Contract.Ensures(Contract.Result<int>() == item.Label.Length);
        return item.Label.Length;
    }

    [Prove] static bool Valid(Item item) => LabelLength(item) >= 0;
    static bool Positive(int n) => n > 0;
    [Prove] static bool ReachesHash() => Positive(1) || Hash(1) == Hash(1);
}
