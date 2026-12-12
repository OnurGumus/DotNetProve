using System;
using System.Numerics;

// Execute the production helpers without contracts or Z3. Use unbounded
// arithmetic to interpret a word, independent of the folder's shifts.
static BigInteger Signed(ulong value, BigInteger modulus)
{
    BigInteger low = value % modulus;
    return low >= modulus / 2 ? low - modulus : low;
}

static void Check(bool correct, string operation, int width, ulong x = 0, ulong y = 0)
{
    if (!correct)
        throw new Exception($"{operation} disagrees with BigInteger at width {width}, x={x}, y={y}");
}

for (int w = 0; w <= 128; w++)
{
    BigInteger modulus = BigInteger.One << w;
    Check(ConstantBits.Mask(w) == BigInteger.Min(ulong.MaxValue, modulus - 1), "Mask", w);
    if (w is 0 or > 64) continue;

    // Every pair of small words, plus boundaries and unmasked inputs.
    ulong sign = (ulong)(modulus / 2);
    ulong mask = (ulong)(modulus - 1);
    ulong[] values = w <= 8 ? new ulong[1 << w] :
        [0, 1, sign - 1, sign, sign + 1, mask - 1, mask, unchecked(mask + 1), ulong.MaxValue];
    if (w <= 8)
        for (int i = 0; i < values.Length; i++) values[i] = (ulong)i;

    foreach (ulong x in values)
    {
        BigInteger a = Signed(x, modulus);
        Check(ConstantBits.SignExtend(x, w) == a, "SignExtend", w, x);
        foreach (ulong y in values)
        {
            BigInteger b = Signed(y, modulus);
            bool fits = b != 0 && a / b >= -modulus / 2 && a / b < modulus / 2;
            Check(ConstantBits.CanFoldSignedDivision(x, y, w) == fits, "CanFoldSignedDivision", w, x, y);
        }
        foreach (ulong count in new ulong[] { 0, 1, (ulong)w - 1, (ulong)w, 63, 64, 65, ulong.MaxValue })
        {
            BigInteger expected = a >> (int)Math.Min(count, 64UL);
            Check(ConstantBits.ArithmeticShiftRight(x, count, w) == expected, "ArithmeticShiftRight", w, x, count);
        }
    }
}
Console.WriteLine("ok   self against BigInteger");
