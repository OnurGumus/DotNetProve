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

public static class ArrayTypeIdentities
{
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
