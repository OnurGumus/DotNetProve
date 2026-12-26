using System.Globalization;
using System.Text;

// Writes specs whose expected answers come from the running .NET, so a rule
// in the prover that differs from it is refuted.
var random = new Random(int.Parse(args[0]));
int count = int.Parse(args[1]);
var specs = new StringBuilder("using System;\n\nstatic class Cases\n{\n    const StringComparison Ordinal = StringComparison.Ordinal;\n");
int next = 0;

// Every character, one spec for each predicate.
foreach (var (name, test) in new (string, Func<char, bool>)[] { ("IsWhiteSpace", char.IsWhiteSpace), ("IsDigit", char.IsDigit) })
{
    var ranges = new List<string>();
    for (int c = 0; c <= char.MaxValue; c++)
    {
        if (!test((char)c)) continue;
        int first = c;
        while (c < char.MaxValue && test((char)(c + 1))) c++;
        ranges.Add($"c >= {first} && c <= {c}");
    }
    specs.AppendLine($"    [Prove] static bool {name}(char c) => char.{name}(c) == ({string.Join(" || ", ranges)});");
}

// Compare a Unicode category against the CLR's independent range test.
specs.AppendLine("    [Prove] static bool Surrogate(char c) => (char.GetUnicodeCategory(c) == System.Globalization.UnicodeCategory.Surrogate) == (c >= 0xd800 && c <= 0xdfff);");

// Keep the date symbolic so these exercise the Gregorian cycle calculation
// even when constant constructors can be evaluated by the host.
foreach (int year in new[] { 4, 100, 400, 1900, 2000, 2100, 9998 })
{
    var t = new DateTimeOffset(year, 12, 31, 23, 59, 59, TimeSpan.FromHours(-2));
    string given = $"if (t.UtcTicks != {t.UtcTicks}L || t.Offset.Ticks != {t.Offset.Ticks}L) return true; ";
    Result("DateTimeOffset t", given, "t.Year", () => t.Year.ToString());
    Result("DateTimeOffset t", given, "t.AddSeconds(1.0).Year", () => t.AddSeconds(1.0).Year.ToString());
}

const string Alphabet = " \t\u00a0\u2003\0ab1\u0661x";
string[] units = ["Days", "Hours", "Minutes", "Seconds", "Milliseconds"];
for (int i = 0; i < count; i++)
{
    TextCase();
    TimeCase();
}
specs.AppendLine("}");
File.WriteAllText(args[2], specs.ToString());

char AnyChar() => Alphabet[random.Next(Alphabet.Length)];
string AnyText(int most) => new(Enumerable.Range(0, random.Next(most + 1)).Select(_ => AnyChar()).ToArray());
string Char(char c) => $"'\\u{(int)c:x4}'";
string Text(string s) => $"\"{string.Concat(s.Select(c => $"\\u{(int)c:x4}"))}\"";
string Bool(bool b) => b ? "true" : "false";
string Long(long v) => v == long.MinValue ? "long.MinValue" : v + "L";
string Double(double d) => double.IsNaN(d) ? "double.NaN" : double.IsInfinity(d) ? d > 0 ? "double.PositiveInfinity" : "double.NegativeInfinity"
    : $"({d.ToString("E17", CultureInfo.InvariantCulture)})";

// Give the characters one at a time, so that no rule sees a literal.
void Expect(string code, string expected, params string[] texts)
{
    var parameters = string.Join(", ", texts.Select((_, i) => $"string s{i}"));
    var given = string.Concat(texts.Select((s, i) => $"if (s{i} == null || s{i}.Length != {s.Length}"
        + string.Concat(s.Select((c, j) => $" || s{i}[{j}] != {Char(c)}")) + ") return true; "));
    specs.AppendLine($"    [Prove] static bool Text{next++}({parameters}) {{ {given}return {code} == {expected}; }}");
}

void TextCase()
{
    string a = AnyText(5), b = AnyText(3);
    char c = AnyChar();
    if (random.Next(2) == 0 && a.Length > 0)
    {
        int at = random.Next(a.Length);
        b = a.Substring(at, random.Next(Math.Min(3, a.Length - at) + 1));
    }
    switch (random.Next(17))
    {
        case 0: Expect("string.IsNullOrWhiteSpace(s0)", Bool(string.IsNullOrWhiteSpace(a)), a); break;
        case 1: Expect("s0.Trim()", Text(a.Trim()), a); break;
        case 2: Expect("s0.TrimStart()", Text(a.TrimStart()), a); break;
        case 3: Expect("s0.TrimEnd()", Text(a.TrimEnd()), a); break;
        case 4: Expect($"s0.Trim({Char(c)})", Text(a.Trim(c)), a); break;
        case 5: Expect($"s0.TrimStart({Char(c)})", Text(a.TrimStart(c)), a); break;
        case 6: Expect($"s0.TrimEnd({Char(c)})", Text(a.TrimEnd(c)), a); break;
        case 7: Expect("s0.StartsWith(s1, Ordinal)", Bool(a.StartsWith(b, StringComparison.Ordinal)), a, b); break;
        case 8: Expect("s0.EndsWith(s1, Ordinal)", Bool(a.EndsWith(b, StringComparison.Ordinal)), a, b); break;
        case 9: Expect($"s0.Contains({Text(b)})", Bool(a.Contains(b)), a); break;
        case 10: Expect($"s0.Contains({Char(c)})", Bool(a.Contains(c)), a); break;
        case 11: Expect($"s0.StartsWith({Char(c)})", Bool(a.StartsWith(c)), a); break;
        case 12: Expect($"s0.EndsWith({Char(c)})", Bool(a.EndsWith(c)), a); break;
        case 13:
            // Build the buffer from input characters so the prover must read
            // the array stores. The runtime supplies the expected UTF-16 text.
            string chars = string.Join(", ", Enumerable.Range(0, a.Length).Select(i => $"s0[{i}]"));
            Expect($"new string(new char[] {{ {chars} }})", Text(new string(a.ToCharArray())), a);
            break;
        case 14: Expect("new string(s0.ToCharArray())", Text(a), a); break;
        case 15:
            int start = random.Next(a.Length + 1);
            int length = random.Next(a.Length - start + 1);
            Expect($"new string(s0.ToCharArray(), {start}, {length})",
                Text(new string(a.ToCharArray(), start, length)), a);
            break;
        default:
            int order = string.CompareOrdinal(a, b);
            // Only the sign is the same in every .NET version for a prefix.
            if (a.StartsWith(b, StringComparison.Ordinal) || b.StartsWith(a, StringComparison.Ordinal))
                Expect("Math.Sign(string.CompareOrdinal(s0, s1))", Math.Sign(order).ToString(), a, b);
            else
                Expect("string.CompareOrdinal(s0, s1)", order.ToString(), a, b);
            break;
    }
}

long AnyDate() => random.Next(4) switch
{
    0 => random.NextInt64(0, DateTime.MaxValue.Ticks + 1),
    1 => random.Next(0, 1000),
    2 => DateTime.MaxValue.Ticks - random.Next(0, 1000),
    _ => new DateTime(2020 + random.Next(10), 1 + random.Next(12), 1 + random.Next(28)).Ticks + random.NextInt64(TimeSpan.TicksPerDay)
};
long AnySpan() => random.Next(5) switch
{
    0 => random.NextInt64(long.MinValue, long.MaxValue),
    1 => random.Next(-1000, 1000),
    2 => long.MaxValue - random.Next(3),
    3 => long.MinValue + random.Next(3),
    _ => random.NextInt64(-TimeSpan.TicksPerDay * 1000, TimeSpan.TicksPerDay * 1000)
};
double AnyDouble() => random.Next(5) switch
{
    0 => random.Next(-100000, 100000),
    1 => (random.NextDouble() - .5) * 1e6,
    2 => (random.NextDouble() - .5) * Math.Pow(10, random.Next(-6, 20)),
    3 => random.Next(-40, 40) / 8.0,
    _ => new[] { 0.0, double.NaN, double.PositiveInfinity, double.NegativeInfinity, 1e308, 5e-324, 3652058, 3652059, 10675199.116730064, 922337203685.47754 }[random.Next(10)]
};

void TimeCase()
{
    var date = new DateTime(AnyDate());
    TimeSpan s = new(AnySpan()), w = new(AnySpan());
    double n = AnyDouble();
    int m = random.Next(3) == 0 ? random.Next(int.MinValue, int.MaxValue) : random.Next(-5000, 5000);
    string unit = units[random.Next(units.Length)];
    string givenDate = $"if (t.Ticks != {date.Ticks}) return true; ", givenSpan = $"if (s.Ticks != {Long(s.Ticks)}) return true; ",
        givenOther = $"if (w.Ticks != {Long(w.Ticks)}) return true; ", givenDouble = $"if ({(double.IsNaN(n) ? "!double.IsNaN(n)" : $"n != {Double(n)}")}) return true; ", givenInt = $"if (m != {m}) return true; ";
    DateTime Add(double x) => unit switch
    {
        "Days" => date.AddDays(x), "Hours" => date.AddHours(x), "Minutes" => date.AddMinutes(x), "Seconds" => date.AddSeconds(x), _ => date.AddMilliseconds(x)
    };
    TimeSpan From(double x) => unit switch
    {
        "Days" => TimeSpan.FromDays(x), "Hours" => TimeSpan.FromHours(x), "Minutes" => TimeSpan.FromMinutes(x), "Seconds" => TimeSpan.FromSeconds(x), _ => TimeSpan.FromMilliseconds(x)
    };
    double total = unit switch { "Days" => s.TotalDays, "Hours" => s.TotalHours, "Minutes" => s.TotalMinutes, "Seconds" => s.TotalSeconds, _ => s.TotalMilliseconds };
    int part = unit switch { "Days" => s.Days, "Hours" => s.Hours, "Minutes" => s.Minutes, "Seconds" => s.Seconds, _ => s.Milliseconds };
    long Clock(DateTime t) => t.Date.Ticks + (int)t.DayOfWeek + t.Hour + t.Minute * 100 + t.Second * 10000 + t.Millisecond + t.TimeOfDay.Ticks;
    switch (random.Next(12))
    {
        case 0 or 1: Result("DateTime t, double n", givenDate + givenDouble, $"t.Add{unit}(n).Ticks", () => Long(Add(n).Ticks)); break;
        case 2: Result("DateTime t, int m", givenDate + givenInt, $"t.Add{unit}(m).Ticks", () => Long(Add(m).Ticks)); break;
        case 3: Result("double n", givenDouble, $"TimeSpan.From{unit}(n).Ticks", () => Long(From(n).Ticks)); break;
        case 4: Result("int m", givenInt, $"TimeSpan.From{unit}((double)m).Ticks", () => Long(From(m).Ticks)); break;
        case 5: Result("TimeSpan s", givenSpan, $"s.Total{unit}", () => Double(total)); break;
        case 6: Result("TimeSpan s", givenSpan, $"s.{unit}", () => part.ToString()); break;
        case 7: Result("TimeSpan s, TimeSpan w", givenSpan + givenOther, "(s + w).Ticks", () => Long((s + w).Ticks)); break;
        case 8: Result("TimeSpan s, TimeSpan w", givenSpan + givenOther, "(s - w).Ticks", () => Long((s - w).Ticks)); break;
        case 9: Result("DateTime t, TimeSpan s", givenDate + givenSpan, "(t + s).Ticks", () => Long((date + s).Ticks)); break;
        case 10: Result("DateTime t, TimeSpan s", givenDate + givenSpan, "(t - s).Ticks", () => Long((date - s).Ticks)); break;
        case 11: Result("DateTime t", givenDate, "t.Date.Ticks + (int)t.DayOfWeek + t.Hour + t.Minute * 100 + t.Second * 10000 + t.Millisecond + t.TimeOfDay.Ticks",
            () => Long(Clock(date))); break;
    }
}

// Where .NET throws, the prover must report a failure of the same kind.
void Result(string parameters, string given, string code, Func<string> run)
{
    try
    {
        string expected = run();
        specs.AppendLine($"    [Prove] static bool Time{next++}({parameters}) {{ {given}return {code} == {expected}; }}");
    }
    catch (Exception e) when (e is ArgumentException or OverflowException)
    {
        string kind = parameters.StartsWith("DateTime") ? "date" : "TimeSpan";
        specs.AppendLine($"    [ProveFails(\"{kind}\")] static bool Throws{next++}({parameters}) {{ {given}return {code} == 0; }}");
    }
}
