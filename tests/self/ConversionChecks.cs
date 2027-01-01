using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Reflection.Emit;

static class ConversionChecks
{
    public static void Run()
    {
        // The runtime's mnemonics supply the target and the .un suffix
        // independently of the two opcode tables in the proof build.
        var names = typeof(OpCodes).GetFields().Select(f => f.GetValue(null)).OfType<OpCode>()
            .Select(o => (Code: (ushort)o.Value, Name: o.Name)).ToDictionary(o => (int)o.Code, o => o.Name);
        int[] widths = [16, 32, 64];
        int conversions = 0;
        for (int op = 0; op <= ushort.MaxValue; op++)
        {
            string name = names.GetValueOrDefault(op) ?? "";
            // Read storage widths from the runtime mnemonics, including
            // the native loads that stay 16 bits on a 16-bit target.
            if (name.StartsWith("ldind.") || name.StartsWith("ldelem.") ||
                name.StartsWith("stind.") || name.StartsWith("stelem."))
            {
                string suffix = name[(name.IndexOf('.') + 1)..];
                foreach (int width in widths)
                {
                    if (suffix == "ref") continue;
                    int size = suffix == "i" ? width : 8 * int.Parse(suffix[1..]);
                    if (name.StartsWith("st"))
                    {
                        if (IlRules.StoreBytes(op, width, 0) * 8 != size)
                            throw new Exception($"Wrong store size for {name}");
                    }
                    else if (!suffix.StartsWith('r') &&
                        (ScalarLayout.LoadBits(op, width) != size ||
                         ScalarLayout.LoadStackBits(op, width) != (suffix == "i" ? width : Math.Max(32, size)) ||
                         IlRules.SignedLoad(op) != suffix.StartsWith('i') ||
                         IlRules.TypedLoad(op) != (suffix != "i" && suffix != "i8")))
                        throw new Exception($"Wrong load for {name} at native width {width}");
                }
            }
            bool check = name.StartsWith("conv.ovf.", StringComparison.Ordinal);
            string to = check ? name[9..].Split('.')[0] :
                name.StartsWith("conv.", StringComparison.Ordinal) ? name[5..] : "";
            bool native = to is "i" or "u";
            bool signed = to is "i" or "i1" or "i2" or "i4" or "i8";
            int bytes = to is "i1" or "u1" ? 1 : to is "i2" or "u2" ? 2 :
                to is "i4" or "u4" ? 4 : to is "i8" or "u8" ? 8 : 0;
            if (native || bytes != 0) conversions++;
            foreach (int width in widths)
            {
                int bits = native ? width : 8 * bytes;
                int stack = bytes == 1 || bytes == 2 ? 32 : bits;
                if (IntegerConversions.TargetBits(op, width) != bits ||
                    IntegerConversions.StackBits(op, width) != stack ||
                    IntegerConversions.SignedTarget(op) != signed ||
                    IntegerConversions.CheckedUnsignedSource(op) != (check && name.EndsWith(".un", StringComparison.Ordinal)))
                    throw new Exception($"Wrong conversion for 0x{op:X4} {name} at native width {width}");
            }
        }
        if (conversions != 30) throw new Exception($"Expected 30 integer conversions, saw {conversions}");

        for (int bits = 1; bits <= 64; bits++)
        {
            BigInteger modulus = BigInteger.One << bits;
            foreach (bool signed in new[] { false, true })
            {
                BigInteger max = (signed ? modulus / 2 : modulus) - 1;
                BigInteger min = signed ? -modulus / 2 : 0;
                if (IntegerConversions.Maximum(bits, signed) != max ||
                    IntegerConversions.Minimum(bits, signed) != (min + modulus) % modulus)
                    throw new Exception($"Wrong endpoints for {bits} bits, signed={signed}");

                ulong sign = (ulong)(modulus / 2);
                ulong[] values = bits <= 8 ? Enumerable.Range(0, 1 << bits).Select(i => (ulong)i).ToArray() :
                    [0, 1, sign - 1, sign, sign + 1, (ulong)(modulus - 1), ulong.MaxValue];
                foreach (ulong value in values)
                {
                    BigInteger number = value % modulus;
                    if (signed && number > max) number -= modulus;
                    for (int target = 1; target <= 64; target++)
                    {
                        BigInteger range = BigInteger.One << target;
                        BigInteger expected = (number % range + range) % range;
                        if (ConstantBits.ResizeWord(value, bits, target, signed) != expected)
                            throw new Exception($"Wrong resize for {value} from {bits} to {target}, signed={signed}");
                    }
                }
            }
        }
        Console.WriteLine("ok   self integer conversions");
    }
}
