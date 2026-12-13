using System;
using System.Linq;

public static class ManagedLengthReads
{
    [Prove] static bool LongAny() => new byte[50000].Any(x => x == 0);
    [Prove] static bool LongAll() => !new byte[50000].All(x => x != 0);
    [Prove] static long LongSum() => new byte[50000].Sum(x => (long)x);
    [Prove] static int LongAggregate() => new byte[50000].Aggregate(0, (n, x) => n + x);
    [Prove] static bool LongAsSpan() => new byte[50000].AsSpan().Length == 50000;
    [Prove] static bool LongSpanCtor() => new Span<byte>(new byte[50000]).Length == 50000;

    [Prove]
    static bool LongImplicitSpan()
    {
        ReadOnlySpan<byte> span = new byte[50000];
        return span.Length == 50000;
    }

    // At 16 bits, these references fit even though four-byte logical IDs
    // would require 65,536 bytes. Exercise both Add and the snapshot.
    [Prove]
    static bool CopyStringReferences()
    {
        const int count = 16384;
        var items = new System.Collections.Generic.List<string>();
        for (int i = 0; i < count; i++)
        {
            Prove.Invariant(i >= 0 && i <= count && items.Count == i);
            Prove.Decreases((long)count - i);
            items.Add("x");
        }
        return items.ToArray().Length == count;
    }

    [Prove] static bool EmptyNullSpan(byte[]? a) => a != null || a.AsSpan().IsEmpty;
    [Prove] static bool AtSignedLimit() => new byte[32767].AsSpan().Length == 32767;
    [ProveFails("returns false")] static bool NativeSpanCanBeLong(Span<byte> s) => s.Length != 50000;
}
