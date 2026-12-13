extern alias External;

// Same names as the dependency, with opposite widths. Test both when
// the dependency is loaded and when only its type references are present.
namespace ArrayTypes
{
    public enum Narrow : long { Zero }
    public enum Wide : byte { Zero }
}

// A System prefix is not enough to turn an enum into a primitive.
namespace System
{
    public enum TinyRow : byte { Zero }
}
public struct TinyRow { public long Value; }
public enum UInt16 : byte { Zero }

public static class ArrayTypeIdentities
{
    [ProveFails("skipped: ambiguous element type UInt16")]
    static bool PrimitiveScalar(ushort n) => n <= 255;

    [ProveFails("skipped: ambiguous element type System.Int16")]
    static bool ExternalScalar(External::System.Int16 n) => (long)n <= 32767;

    [ProveFails("skipped: ambiguous element type System.Int16")]
    static int GuardedAllocation(External::System.Int16 n) =>
        (long)n == 0x20000000L ? new long[0x20000000].Length : 0;

    public struct Thin { public External::ArrayTypes.Narrow Value; }
    public struct Thick { public External::ArrayTypes.Wide Value; }
    public struct ExternalRow { public External::System.UInt32 Value; }

    [ProveFails("skipped: ambiguous element type System.UInt32")]
    static bool ExternalPrimitive(External::System.UInt32[] a) => a.Length != 0x40000000;

    [ProveFails("skipped: ambiguous element type System.UInt32")]
    static bool ExternalPrimitiveField(ExternalRow[] a) => a.Length != 0x40000000;

    [ProveFails("skipped: ambiguous element type ArrayTypes.Narrow")]
    static bool ExternalRowLength(Thin[] a) => a.Length != 0x20000000;

    [ProveFails("skipped: ambiguous element type ArrayTypes.Narrow")]
    static bool ExternalAlias(Thin[] a, Thin[] b) => a != b || a.Length != 0x20000000;

    [ProveFails("skipped: ambiguous element type ArrayTypes.Narrow")]
    static bool ExternalEnumLength(External::ArrayTypes.Narrow[] a) => a.Length != 0x20000000;

    [ProveFails("skipped: ambiguous element type ArrayTypes.Wide")]
    static int ExternalAllocation() => new Thick[0x20000000].Length;

    [ProveFails("returns false")]
    static bool ShortNameLength(System.TinyRow[] a, TinyRow[] unused) => a.Length != 0x20000000;

    [ProveFails("returns false")]
    static bool EnumStorageAlias(System.TinyRow[] a, byte[] b) => (object)a != b;
}

public static class StaticReads
{
    static long stable = 0;
    static int mutable;

    [Prove]
    static bool FrameworkRead() => System.Threading.Volatile.Read(ref stable) == 0;

    public static void Update() => External::System.Threading.Volatile.Read(ref mutable);

    [ProveFails("skipped: static field StaticReads::mutable, which a method may set")]
    static bool ExternalReadCanWrite() => mutable == 0;

    [ProveFails("skipped: an unrecognized implementation of System.Threading.Volatile::Read")]
    static bool ExternalReadIsNotIntrinsic()
    {
        short value = 0;
        return External::System.Threading.Volatile.Read(ref value) == 0;
    }
}
