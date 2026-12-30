// Compile as an unsigned library with a framework name and as its caller.
#if LOCAL
#pragma warning disable CS0436 // Deliberately shadow the framework type.
namespace System
{
    public static class BitConverter
    {
#if WRITES
        public static int Last;
        public static int SingleToInt32Bits(float x) => Last = -1;
#else
        public static int SingleToInt32Bits(float x) => -1;
#endif
    }
}

static class Local
{
    [Prove]
    static bool LocalBody(float x) => System.BitConverter.SingleToInt32Bits(x) == -1;
}
#else
extern alias Other;
using System.Diagnostics.Contracts;
using Custom = Other::System.BitConverter;

static class Caller
{
    [Prove]
    static bool Framework(float x) => !(x > 0f) || System.BitConverter.SingleToInt32Bits(x) >= 0;

    [Prove]
    static bool External(float x) => !(x > 0f) || Custom.SingleToInt32Bits(x) >= 0;

    public static void Predicate(float[] xs)
    {
        Contract.Requires(xs != null);
        Contract.Ensures(Contract.ForAll(0, xs!.Length, i => Custom.SingleToInt32Bits(xs[i]) == -1));
    }
}
#endif
