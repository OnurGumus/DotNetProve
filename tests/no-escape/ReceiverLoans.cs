using System.Diagnostics.Contracts;

public static class ReceiverLoans
{
    public interface ICfg { [BorrowedReceiver] int Get(); }
    [AssumeContract("ReceiverLoans/ICfg::Get")]
    static int ValueOnly(ICfg cfg)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return 0;
    }
    sealed class Explicit : ICfg { int ICfg.Get() => 1; }
    class Base : ICfg { public virtual int Get() => 2; }
    sealed class Derived : Base { public override int Get() => 3; }
    static int ReadConfig([Borrowed] ICfg cfg) => cfg.Get();

    class Settings
    {
        readonly string name = "sample";
        public virtual string this[string key] { [BorrowedReceiver] get => name; }
    }
    sealed class More : Settings { public override string this[string key] => "more"; }
    static string ReadName([Borrowed] Settings settings) => settings["Name"];

    interface IWrite { [BorrowedReceiver] int Write(); }
    sealed class Writing : IWrite
    {
        int count;
        int IWrite.Write() => ++count;
    }
    static int BadWriter([Borrowed] IWrite cfg) => cfg.Write();

    class Retaining
    {
        static Retaining saved;
        [BorrowedReceiver] public virtual void Save() { }
        sealed class Bad : Retaining { public override void Save() => saved = this; }
    }
    static void BadRetention([Borrowed] Retaining c) => c.Save();

    class Child { public int Count; }
    class Parent
    {
        readonly Child child = new Child();
        [BorrowedReceiver] public virtual int Change() => ++child.Count;
    }
    static int BadChild([Borrowed] Parent p) => p.Change();

    class Mover
    {
        static void Move([Owned] Mover m) { }
        [BorrowedReceiver] public virtual void HandOff() => Move(this);
    }
    static void BadMove([Borrowed] Mover m) => m.HandOff();

    class Caching
    {
        int cached;
        public virtual int Value => cached != 0 ? cached : (cached = 1);
    }

    [AssumeBorrowedReceiver(typeof(Caching), "get_Value")]
    static int AssumedWriter([Borrowed] Caching cfg) => cfg.Value;

    interface IRead { int Read(); }
    interface IMixed { int Read(); }
    interface IStrict { [BorrowedReceiver] int Read(); }
    sealed class OpaqueReader : IRead, IMixed, IStrict
    {
        public int Read() => Lookup();
        static int Lookup() => typeof(OpaqueReader).Name.Length;
    }
    sealed class LateWriter : IRead
    {
        int cached;
        // The unsupported ldtoken stops analysis before the store to this.cached.
        public int Read() => cached = typeof(LateWriter).Name.Length;
    }
    sealed class ConstantReader : IRead { public int Read() => 1; }
    sealed class UpdatingReader : IMixed
    {
        int reads;
        public int Read() => ++reads;
    }

    [AssumeBorrowedReceiver(typeof(IRead), "Read")]
    static int PartialRead([Borrowed] IRead reader) => reader.Read();
    [AssumeBorrowedReceiver(typeof(IMixed), "Read")]
    static int MixedRead([Borrowed] IMixed reader) => reader.Read();
    static int StrictRead([Borrowed] IStrict reader) => reader.Read();
    [AssumeBorrowedReceiver(typeof(IRead), "Read")]
    static int WriteAfterRead([Borrowed] IRead reader, [Borrowed] int[] data) => data[0] = reader.Read();

    public interface IExternal { int Get(int index); int Get(string name); }
    [AssumeBorrowedReceiver(typeof(IExternal), "Get", typeof(string))]
    static int Trusted([Borrowed] IExternal cfg) => cfg.Get("key");
    static int TrustedCaller([Borrowed] IExternal cfg) => Trusted(cfg);
    [AssumeBorrowedReceiver(typeof(IExternal), "Get", typeof(string))]
    static int OtherOverload([Borrowed] IExternal cfg) => cfg.Get(1);
    [AssumeBorrowedReceiver(typeof(IExternal), "Gte", typeof(string))]
    static int Typo([Borrowed] IExternal cfg) => cfg.Get("key");
    [AssumeBorrowedReceiver(typeof(IExternal), "Get", typeof(bool))]
    static int WrongOverload([Borrowed] IExternal cfg) => cfg.Get("key");

    interface ICombined { [BorrowedReceiver, NoThrow] int AdditionalPromise(); }
    sealed class Combined : ICombined { public int AdditionalPromise() => (new int[0])[0]; }

    class Echo
    {
        [BorrowedReceiver] public virtual string Lookup(string key) => key;
    }
    static string ReadString([Borrowed] Echo echo) => echo.Lookup("name");

    interface IUnknown { int Get(); }
    static int NoPromise([Borrowed] IUnknown cfg) => cfg.Get();

    interface IAbsent { [BorrowedReceiver] int Missing(); }
    static int NoBody([Borrowed] IAbsent cfg) => cfg.Missing();

    interface IResult { [BorrowedReceiver] Child Build(); }
    static Child UnsupportedResult([Borrowed] IResult cfg) => cfg.Build();
}
