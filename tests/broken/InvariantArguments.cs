using System.Diagnostics.Contracts;

public sealed class Reservoir
{
    int _level;
    [ContractInvariantMethod] void Inv() => Contract.Invariant(_level >= 0);

    public static void DrainVoid(Reservoir r)
    {
        if (r != null) r._level = -1;
    }

    public static void DrainContract(Reservoir r)
    {
        Contract.Requires(r != null);
        r._level = -1;
    }

    // The original argument still belongs to the caller.
    public static void DrainAndReplace(Reservoir r, Reservoir replacement)
    {
        Contract.Requires(r != null && replacement != null);
        r._level = -1;
        r = replacement;
        r._level = 0;
    }

    public static void Restore(Reservoir r)
    {
        if (r == null) return;
        r._level = -1;
        r._level = 0;
        Accept(r);
    }

    static void ResetLevel(Reservoir r)
    {
        Contract.Requires(r != null);
        r._level = 0;
    }

    [Prove] public static bool ResetPreserves(Reservoir r)
    {
        if (r == null) return true;
        ResetLevel(r);
        return r._level >= 0;
    }

    static void Accept(Reservoir r) { Contract.Requires(r != null); }
    public void PassBroken()
    {
        _level = -1;
        Accept(this);
        _level = 0;
    }
}

public sealed class Reading
{
    int _n;
    [ContractInvariantMethod] void Inv() => Contract.Invariant(_n >= 0);

    // A private method can start on a temporarily invalid receiver.
    Reading ReturnSelf() { Contract.Requires(true); return this; }

    public sealed class Holder
    {
        readonly Reading _item = new Reading();

        public Reading FieldReturn()
        {
            Contract.Requires(_item != null);
            var alias = _item;
            alias._n = -1;
            return _item;
        }

        Reading GetItem() { Contract.Requires(true); return _item; }

        public Reading ViaGetter()
        {
            Contract.Requires(_item != null);
            _item._n = -1;
            return GetItem();
        }

        public Reading ReadItem() { Contract.Requires(true); return _item; }

        public Reading ViaPublicGetter()
        {
            Contract.Requires(_item != null);
            _item._n = -1;
            return ReadItem();
        }

        void BreakItem()
        {
            Contract.Requires(true);
            if (_item != null) _item._n = -1;
        }

        [Prove] public bool FirstReadAfterWrite()
        {
            BreakItem();
            return _item == null || _item._n >= 0;
        }

        [Prove] public bool ValidOnRead() => _item == null || _item._n >= 0;

        [Prove] public bool TrustFieldReturn()
        {
            if (_item == null) return true;
            var r = FieldReturn();
            return r == null || r._n >= 0;
        }
    }
}

public class BaseReading
{
    protected int Value;
    [ContractInvariantMethod] void BaseInv() => Contract.Invariant(Value >= 0);
}

public sealed class DerivedReading : BaseReading
{
    private DerivedReading() { }
    [ContractInvariantMethod] void Inv() => Contract.Invariant(Value >= -1);

    public BaseReading ReturnAsBase()
    {
        Value = -1;
        return this;
    }
}
