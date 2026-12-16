using System;
using System.Numerics;
using System.Reflection.Metadata;

// Exercise the production call chains with contracts erased. Derive the
// expected answers independently of IL decoding and the solver.
static class CallerTests
{
    static void Check(bool ok, string area)
    {
        if (!ok) throw new Exception($"Unexpected {area}");
    }

    public static void Run()
    {
        foreach (int width in new[] { 16, 32, 64 })
        {
            int bytes = width / 8;
            Check(StorageLayout.ReferenceBytes(width) == bytes, "reference stride");
            Check(StorageLayout.SequenceStride(width, 't', sizeof(int)) == bytes, "string reference stride");
            foreach (int size in new[] { 1, 2, 4, 8, 16 })
            {
                int row = StorageLayout.RowBytes(size, false);
                Check(StorageLayout.SequenceStride(width, 'r', row) == bytes, "class reference stride");
                Check(StorageLayout.SequenceStride(width, 's', size) == size, "inline value stride");
            }
            Check(ScalarLayout.Size("IntPtr", false, false, width) == bytes, "native stride");
            Check(ScalarLayout.Size("Double", false, false, width) == sizeof(double), "double stride");
            Check(ScalarLayout.Size("Decimal", true, false, width) == sizeof(decimal), "decimal stride");
            Check(ScalarLayout.LoadWidth((int)ILOpCode.Ldind_i, width) == width, "native load");
            Check(ScalarLayout.LoadWidth((int)ILOpCode.Ldelem_u2, width) == 32, "ushort promotion");
            Check(WordOperations.WrapOffset(ulong.MaxValue, width) == (BigInteger.One << width) - 1, "offset wrap");
            foreach (bool zero in new[] { false, true })
            foreach (int stride in new[] { 1, 2, 3, 4, 8, 16, int.MaxValue })
            {
                BigInteger available = (BigInteger.One << width) - 1 - (width == 32 && !zero ? 12 : 0);
                ulong limit = StorageLayout.ArrayLimit(width, zero, int.MaxValue, stride);
                Check(limit == BigInteger.Min(int.MaxValue, available / stride), "allocation bound");
                foreach (ulong maximum in new ulong[] { 0, 1, 2, 100, (ulong)Array.MaxLength, int.MaxValue })
                {
                    ulong last = StorageLayout.InputGrowthLimit(width, zero, stride, maximum);
                    // Account for both headers and both buffers in bytes, without
                    // using the production division or its closed-form solution.
                    bool Fits(BigInteger n) => 24 + (n + BigInteger.Min(2 * n, maximum)) * stride <= uint.MaxValue;
                    if (width == 32 && !zero)
                    {
                        Check(last <= maximum && Fits(last), "growth fits");
                        Check(last == maximum || !Fits(last + 1), "last growth count");
                    }
                    else Check(last == maximum, "no extra growth bound");
                }
            }
        }
        for (int i = 0; i <= ushort.MaxValue; ++i)
        {
            char c = (char)i;
            Check(TextMemory.Decode(TextMemory.Octet(c, false), TextMemory.Octet(c, true)) == c, "UTF-16");
        }
        Check(TextMemory.Offset(int.MaxValue, true) == uint.MaxValue, "last UTF-16 byte");
        Check(!BlockRules.Window(int.MaxValue - 1, int.MaxValue, 3), "instruction window overflow");
        Check(BlockRules.Window(int.MaxValue - 3, int.MaxValue, 3), "last instruction window");
        Check(StorageLayout.RowBytes(int.MaxValue / 8, false) == -1, "row presence byte");

        for (int a = -128; a <= 127; a++)
        for (int b = -128; b <= 127; b++)
        {
            ulong x = unchecked((byte)a), y = unchecked((byte)b);
            Check(WordOperations.Compare("bvsge", x, y, 8) == (a >= b), "signed comparison");
            Check(WordOperations.Compare("bvult", x, y, 8) == (x < y), "unsigned comparison");
            if (b == 0 || a == -128 && b == -1) continue;
            Check(unchecked((long)WordOperations.DivideWords(x, y, 8, false)) == a / b, "signed division");
            Check(unchecked((long)WordOperations.DivideWords(x, y, 8, true)) == a % b, "signed remainder");
        }
        Check(QueryRules.Magnitude(1UL << 63, 64) == 1UL << 63, "minimum Int64 magnitude");
        Check(!EvidenceRules.SimpleWord(false, true, 0), "zero-width witness");
        Check(!SuggestionRules.ValidDomain("unknown", "unsat"), "missing witness");
        Check(!SuggestionRules.ValidDomain("sat", "unknown"), "unresolved obligation");
        Check(SuggestionRules.NeedsHints(false, 1, 2, false, false, false), "partial width coverage");
        Check(!SuggestionRules.NeedsHints(false, 2, 2, false, false, false), "complete width coverage");
        Check(!ScheduleSteps.BuilderReady(true, true, false), "repeated suspension");
        Check(ScheduleSteps.AtomicIndex("CompareExchange", 3, 2) == -1, "missing comparand");
        for (int owner = -1; owner < 4; owner++)
        for (int worker = 0; worker < 4; worker++)
        {
            int depth = owner == -1 ? 0 : 2;
            int enter = ScheduleSteps.MonitorDepth(owner, worker, depth, true);
            Check(enter == (owner == -1 ? 1 : owner == worker ? 3 : -1), "monitor enter");
            int exit = ScheduleSteps.MonitorDepth(owner, worker, depth, false);
            Check(exit == (owner == worker ? 1 : -1), "monitor exit");
        }
        Console.WriteLine("ok   storage, UTF-16, division, discovery, witnesses and monitor callers");
    }
}
