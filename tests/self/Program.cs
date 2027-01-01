using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Reflection.Metadata;

if (args is ["--references", var assembly, var report])
{
    ProductionCallers.Write(assembly, report);
    return;
}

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

// Compare the raw CLR shifts before the SMT layer handles overshifts.
foreach (int count in new[] { int.MinValue, -65, -64, -1, 0, 1, 31, 32, 63, 64, 65, int.MaxValue })
    foreach (ulong word in new[] { 0UL, 1UL, 0x8000000000000000UL, 0xFEDCBA9876543210UL, ulong.MaxValue })
        if (WordShifts.Left(word, count) != word << count || WordShifts.Right(word, count) != word >> count ||
            WordShifts.Arithmetic((long)word, count) != (long)word >> count)
            throw new Exception($"Shift mismatch for 0x{word:x} by {count}");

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
            Check(Math.Sign(ConstantBits.SignedOrder(x, y, w)) == a.CompareTo(b), "SignedOrder", w, x, y);
            bool fits = b != 0 && a / b >= -modulus / 2 && a / b < modulus / 2;
            Check(ConstantBits.CanFoldSignedDivision(x, y, w) == fits, "CanFoldSignedDivision", w, x, y);
            if (fits)
            {
                Check(unchecked((long)WordOperations.DivideWords(x, y, w, false)) == a / b, "signed quotient", w, x, y);
                Check(unchecked((long)WordOperations.DivideWords(x, y, w, true)) == a % b, "signed remainder", w, x, y);
            }
            if (y != 0)
            {
                Check(WordOperations.UnsignedDivision(x, y, false) == (BigInteger)x / y, "unsigned quotient", w, x, y);
                Check(WordOperations.UnsignedDivision(x, y, true) == (BigInteger)x % y, "unsigned remainder", w, x, y);
            }
        }
        foreach (ulong count in new ulong[] { 0, 1, (ulong)w - 1, (ulong)w, 63, 64, 65, ulong.MaxValue })
        {
            int distance = (int)Math.Min(count, 64UL);
            BigInteger low = x % modulus;
            Check(ConstantBits.ShiftLeft(x, count, w) == ((low << distance) % modulus), "ShiftLeft", w, x, count);
            Check(ConstantBits.LogicalShiftRight(x, count, w) == low >> distance, "LogicalShiftRight", w, x, count);
            BigInteger expected = a >> distance;
            Check(ConstantBits.ArithmeticShiftRight(x, count, w) == expected, "ArithmeticShiftRight", w, x, count);

            // Follow the interpreter through opcode selection and truncation.
            ulong Fold(ILOpCode code) => ConstantEvaluator.Normalize(
                ConstantEvaluator.Shift(x, count, w, InstructionSemantics.ShiftOperator((int)code)), w);
            Check(Fold(ILOpCode.Shl) == (low << distance) % modulus, "shl", w, x, count);
            Check(Fold(ILOpCode.Shr_un) == low >> distance, "shr.un", w, x, count);
            Check(Fold(ILOpCode.Shr) == (expected & mask), "shr", w, x, count);
        }
    }

    // Unsigned operation maxima must fit exactly in the chosen widths.
    BigInteger largest = modulus - 1;
    Check(2 * largest < BigInteger.One << OverflowMath.ArithmeticBits(w, false), "sum width", w);
    Check(largest * largest < BigInteger.One << OverflowMath.ArithmeticBits(w, true), "product width", w);
    for (int target = 1; target <= 64; target++)
        Check(OverflowMath.ComparisonBits(w, target) == Math.Max(w, target) + 1, "comparison width", w);
}

foreach (int seconds in new[] { 0, 1, 300, 2_147_483, 2_147_484, int.MaxValue })
    if (SolverTimeout.Milliseconds(seconds) != Math.Min((long)seconds * 1000, int.MaxValue))
        throw new Exception($"Wrong timeout for {seconds} seconds");
Console.WriteLine("ok   self against BigInteger");

foreach (var a in Enum.GetValues<Reachability>())
foreach (var b in Enum.GetValues<Reachability>())
{
    var expected = a == Reachability.Possible || b == Reachability.Possible ? Reachability.Possible
        : a == Reachability.Unknown || b == Reachability.Unknown ? Reachability.Unknown
        : Reachability.Impossible;
    if (InputCases.Union(a, b) != expected)
        throw new Exception($"Wrong reachability for {a} and {b}");
}
Console.WriteLine("ok   self reachability");

// Check every runnable/sleeping pair with an eligible selected worker.
for (int runnable = 1; runnable < 16; runnable++)
for (int sleeping = 0; sleeping < 16; sleeping++)
for (int chosen = 0; chosen < 4; chosen++)
{
    bool eligible = (runnable & (1 << chosen)) != 0 && (sleeping & (1 << chosen)) == 0;
    if (((ScheduleReduction.Eligible(runnable, sleeping) & (1 << chosen)) != 0) != eligible)
        throw new Exception($"Wrong eligibility for {runnable}, {sleeping}, worker {chosen}");
    if (!eligible) continue;
    int expected = 0;
    for (int worker = 0; worker < 4; worker++)
    {
        int bit = 1 << worker;
        if ((runnable & bit) != 0 && (worker < chosen || (sleeping & bit) != 0))
            expected |= bit;
    }
    if (ScheduleReduction.SleepCandidates(runnable, sleeping, chosen) != expected)
        throw new Exception($"Wrong sleep candidates for {runnable}, {sleeping}, worker {chosen}");
}
Console.WriteLine("ok   self sleep candidates");

// Compare GenericArgsAt with a linear scan, including adjacent brackets,
// compiler-generated names and malformed inputs. SplitArgs is checked
// against known pieces and the original single-pass algorithm.
static void CheckName(string name)
{
    int expected = -1;
    for (int i = 1; i < name.Length; i++)
        if (name[i] == '<' && !"/.<,".Contains(name[i - 1]))
        {
            expected = i;
            break;
        }
    if (World.GenericArgsAt(name) != expected)
        throw new Exception($"Wrong generic argument offset for '{name}'");

    var pieces = new List<string>();
    int start = 0, depth = 0;
    for (int i = 0; i < name.Length; i++)
    {
        if (name[i] is '<' or '[') depth++;
        else if (name[i] is '>' or ']') depth--;
        else if (name[i] == ',' && depth == 0)
        {
            pieces.Add(name[start..i]);
            start = i + 1;
        }
    }
    pieces.Add(name[start..]);
    if (!World.SplitArgs(name).SequenceEqual(pieces))
        throw new Exception($"Wrong split for '{name}'");
}

static void CheckNames(string prefix, int remaining)
{
    CheckName(prefix);
    if (remaining > 0)
        foreach (char c in "a/.,<>[]") CheckNames(prefix + c, remaining - 1);
}

foreach (string name in new[] { "", "Ω<😀>::M", "Closure/<>c::Run", "A\0B" })
    if (TypeNames.Short(name) != name || TypeNames.Short(name + "(Foo(Int32))String") != name)
        throw new Exception($"Wrong method key for '{name}'");

if (!TypeNames.FrameworkReference("System.Runtime", "B03F5F7F11D50A3A") ||
    TypeNames.FrameworkReference("System.Runtime", "7CEC85D7BEA7798E") ||
    TypeNames.FrameworkReference("Other", "B03F5F7F11D50A3A"))
    throw new Exception("Wrong framework name or public key token");

CheckNames("", 6);
// A maximum-length string on the 16-bit model can have one more part
// than fits in that model's address space. Keep the final empty part.
CheckName(new string(',', short.MaxValue - 1));
CheckName(new string(',', short.MaxValue));
CheckName(new string('x', short.MaxValue));
CheckName("System.Collections.Generic.List`1/Enumerator<Int32>");
CheckName("Outer/<>c__DisplayClass0_0<T>");
// A nested type can inherit its outer type's arguments without declaring
// any of its own. Only one of the three commas separates those arguments.
string enumerator = typeof(Dictionary<Dictionary<int[,], string>, bool>.Enumerator)
    .GetGenericTypeDefinition().FullName!.Replace('+', '/');
string[] expectedArgs = ["System.Collections.Generic.Dictionary`2<Int32[,],String>", "Boolean"];
string constructed = enumerator + "<" + string.Join(",", expectedArgs) + ">";
int boundary = World.GenericArgsAt(constructed);
if (boundary != enumerator.Length || !World.SplitArgs(constructed[(boundary + 1)..^1]).SequenceEqual(expectedArgs))
    throw new Exception($"Wrong nested argument list for '{constructed}'");
string[] arguments = ["", "A", "Box<T>", "Int32[,]", "Pair<T[,],U[,,]>", "Pair<A,Pair<B,C>>", "Outer/<>c<X,Y>", "Ω<😀>"];
foreach (string a in arguments)
    foreach (string b in arguments)
        foreach (string c in arguments)
        {
            string list = $"{a},{b},{c}";
            if (!World.SplitArgs(list).SequenceEqual(new[] { a, b, c }))
                throw new Exception($"Wrong argument boundaries for '{list}'");
        }
Console.WriteLine("ok   self type name parsing");
DecoderChecks.Run();
if (args.Length == 1)
{
    DecoderChecks.WriteInvalidConstructors(args[0]);
    DecoderChecks.WriteSlotFixtures(args[0]);
    LoopFixtures.Write(args[0]);
}
MemoryChecks.Run();
ConversionChecks.Run();
RuleChecks.Run();
CacheChecks.Run();
SourceChecks.Run();
SemanticsChecks.Run();
CompositionChecks.Run();
CallerTests.Run();
EngineChecks.Run();
MonitorChecks.Run();
ScheduleKeys.Run();
