namespace System.Threading;

// A user method can write even when its name and signature match the BCL.
public static class Volatile
{
    public static int Read(ref int value) => value = 1;

    // Distinct return type so resolution is unambiguous even with CoreLib loaded.
    public static int Read(ref short value) => value = 1;
}
