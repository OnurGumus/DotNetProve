using System;
using System.Diagnostics.Contracts;
using System.Runtime.InteropServices;
using DotNetProve;
using Microsoft.Extensions.Configuration;

[assembly: TrustBorrowedReceiver(typeof(IConfig), "get_Item", typeof(string))]
[assembly: TrustBorrowedGetters(typeof(ISettings))]
[assembly: TrustBorrowedReceiver(typeof(IReader))]
[assembly: TrustBorrowedGetters(typeof(Cache))]
[assembly: Trust(typeof(Remote), Contracts.All)]
[assembly: Trust(typeof(Math), Contracts.Pure | Contracts.Deterministic)]
[assembly: Trust(typeof(External), Contracts.OpaqueDeterministic)]

public interface IConfig { int this[string key] { get; set; } int this[int index] { get; } }
public interface ISettings { int Size { get; set; } int get_Fake(); int Unused { get; } }
public class Settings : ISettings
{
    public int Size { get; set; }
    public int get_Fake() => 0;
    // Unsupported in ownership analysis. No caller reads it.
    public int Unused => typeof(Settings).Name.Length;
}
public interface IReader { int Read(); int Get(int key); }
public interface ILocal { int Read(); }
public class Cache
{
    int reads;
    public virtual int Size => ++reads;
}

static class Platform
{
    [DllImport("fixture")] public static extern int Read(int n);
}

static class External
{
    [OpaqueDeterministic] public static int Lookup(int n) => (int)Math.Sin(n);
    [DllImport("fixture")] public static extern int Native(int n);
    public static T Echo<T>(T value) => throw new NotImplementedException();
    public static int Floor(int n) => (int)Math.Sin(n);
    public static int Score(int n) => (int)Math.Cos(n);
}

static class Cases
{
    static int Exact([Borrowed] IConfig config) => config["key"];
    static int WrongOverload([Borrowed] IConfig config) => config[0];
    static int Getter([Borrowed] ISettings x) => x.Size;
    static int Fake([Borrowed] ISettings x) => x.get_Fake();
    static void Setter([Borrowed] ISettings x) => x.Size = 1;
    static int Any([Borrowed] IReader x) => x.Read() + x.Get(1);
    static int Mutation([Borrowed] Cache x) => x.Size;
    static string ReadDirectly([Borrowed] IConfiguration config) => config["Api:Retries"];
    static string ReadHost([Borrowed] IConfiguration config) => config["Api:Host"];
    static void Write([Borrowed] IConfiguration config) => config["Api:Host"] = "remote";

    [Trusted, AssumeBorrowedReceiver(typeof(ILocal), "Read")]
    static int Local([Borrowed] ILocal x) => x.Read();
    static int Indirect([Borrowed] ILocal x) => Local(x);
    [AssumeBorrowedReceiver(typeof(ILocal), "Read")]
    static int Mixed([Borrowed] IConfig config, [Borrowed] ILocal x) => config["key"] + x.Read();
    [Trusted]
    static int Unrelated([Borrowed] ILocal x) => x.Read();

    [Trusted, AssumeContract("External::Score")]
    static int Score(int n)
    {
        Contract.Requires(n > 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return 0;
    }

    [AssumeContract("External::Floor")]
    static int Floor(int n)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return 0;
    }

    [AssumeContract("External::Echo<Int32>")]
    static int EchoInt(int n)
    {
        Contract.Ensures(Contract.Result<int>() == n);
        return n;
    }

    [AssumeContract("External::Echo<String>")]
    static string EchoString(string s)
    {
        Contract.Ensures(Contract.Result<string>() == s);
        return s;
    }

    [Prove] static bool ClosedInt(int n) => External.Echo(n) == n;
    [Prove] static bool ClosedString(string s) => External.Echo(s) == s;
    [NoThrow] static int CheckThrow(int n) => External.Native(n);
    [NoThrow, NoAlloc] static int CheckBoth(int n) => External.Native(n);
    [NoAlloc, NoThrow] static int Effects(int n) => External.Floor(n);
    [Prove] static bool Native(int n) => External.Native(n) == External.Native(n);
    [NoAlloc] static int Allocation(int n) => External.Lookup(n);

    [NoThrow, NoAlloc, NoOverflow] static int PlatformRead(int n) => Platform.Read(n);
    [Prove] static bool PlatformSame(int n) => Platform.Read(n) == Platform.Read(n);
    static int BoundaryBorrow([Borrowed] int[] items) => Remote.Length(items);
    static void BoundaryTransfer([Borrowed] int[] items) => Remote.Consume(items);
    [NoAlloc, NoThrow, NoOverflow]
    static int BoundaryEffects(int n)
    {
        Remote.Log(n);
        return Remote.Read(n);
    }
    [Prove] static bool BoundaryWrite()
    {
        var a = new int[1];
        Remote.Set(a);
        return a[0] == 1;
    }
    [Prove] static bool BoundaryReachable()
    {
        var a = new int[1];
        Remote.Set(a);
        return false;
    }
    [Prove] static bool BoundaryMutable()
    {
        var a = new int[1];
        Remote.Modify(a);
        return a[0] == 0;
    }
    [Prove] static bool BoundaryReadOnly()
    {
        var a = new int[1];
        Remote.Observe(a);
        return a[0] == 0;
    }
    [Prove] static bool BoundaryContract() => Remote.Limit(1) >= 0;
    [Prove] static bool BoundaryBadInput() => Remote.Limit(0) >= 0;
    [Prove] static bool BoundaryUnknown(int n) => Remote.Read(n) == 42;
    [Prove] static bool BoundaryIndependent(int n) => Remote.Read(n) == Remote.Read(n);
    [Prove] static bool BoundaryAfter(int n) { Remote.Log(n); return n != 0; }
    [NoThrow] static int BoundaryArgument(int n) => Remote.Read(12 / n);
    [Prove] static bool BoundaryMixed(int n) => Remote.Limit(1) >= 0 && Library.Score(n) >= 0;
    [Prove] static bool Referenced(int n) => Library.Score(n) >= 0;
    [Prove] static bool Value() => External.Score(2) >= 0;
    [Prove] static bool BadInput() => External.Score(0) >= 0;
    [Prove] static bool Stable(int n) => External.Lookup(n) == External.Lookup(n);
    [Trusted, OpaqueDeterministic]
    static int ApprovedLookup(int n) => (int)Math.Atan(n);

    static int Quote(int n)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return ApprovedLookup(n) & int.MaxValue;
    }

    [Prove] static bool ApprovedCaller(int n) => Quote(n) >= 0;
    static int Restricted(int n)
    {
        Prove.Assume(n >= 0);
        return n;
    }
    [Trusted, Prove]
    static bool Hidden(int n) => Restricted(n) >= 0 && Quote(n) >= 0;

    static int Other(int n) => (int)Math.Tan(n);
    [Trusted, Prove, NoAlloc, OpaqueDeterministic("Cases::Other")]
    static bool NamedAllocation(int n) => Other(n) == Other(n);
    [Trusted, Prove, OpaqueDeterministic("Cases::Other")]
    static bool Named(int n) => Other(n) == Other(n);
    [Prove, OpaqueDeterministic("Cases::Other")]
    static bool MixedHelpers(int n) => External.Lookup(n) == External.Lookup(n) && Other(n) == Other(n);
}
