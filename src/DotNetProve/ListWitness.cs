using System.Globalization;
using System.Numerics;
using System.Text;
using System.Text.RegularExpressions;
using System.Text.Json.Serialization;

// A typed tree shared by the text report, the replay worker and the editor.
// Never reparse pretty-printed F# as executable source.
sealed record ListValueModel(string kind, string value, ListValueModel[]? items = null, string[]? fields = null,
    [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] uint? stringId = null,
    [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingDefault)] bool intern = false,
    [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] ushort[]? utf16 = null)
{
    // JSON string serialization replaces unpaired surrogates. Carry the
    // original code units separately for those strings only.
    public static ListValueModel Text(string text, uint id, bool intern)
    {
        for (int i = 0; i < text.Length; i++)
        {
            if (!char.IsSurrogate(text[i])) continue;
            if (char.IsSurrogatePair(text, i)) { i++; continue; }
            return new("String", text, stringId: id, intern: intern, utf16: text.Select(c => (ushort)c).ToArray());
        }
        return new("String", text, stringId: id, intern: intern);
    }

    public string StringValue() => utf16 == null ? value : new string(Array.ConvertAll(utf16, c => (char)c));
}

sealed partial class Proof
{
    readonly Dictionary<string, (ListV List, string Element)> _listInputs = new();
    readonly Dictionary<string, (ListV Expected, ListV Actual, bool Subsequence)> _filterChecks = new();
    sealed record ListExample(Dictionary<string, ListValueModel> Inputs, string? Difference);
    readonly HashSet<string> _singleRows = new();
    ListExample? _listExample;

    static string ListText(ListValueModel v) => v.kind switch
    {
        "list" => "[" + string.Join("; ", v.items!.Select(ListText)) + "]",
        "record" => "{ " + string.Join("; ", v.fields!.Zip(v.items!, (f, x) => f + " = " + ListText(x))) + " }",
        "case" => TypeShort(v.value) + " " + ListText(v.items![0]),
        "String" => Quoted(v.value, v.value.Length),
        "Decimal" => v.value + "m",
        _ => v.value
    };

    // Only refine a confirmed counterexample. Request the entire example in
    // one model, including earlier inputs, real quantifiers and any exact
    // sum constraints. Failure to find a short input leaves the verdict alone.
    ListExample? ListExampleFor(int index, string inputs, string witnessFacts, bool unitMapExample, int seconds, ref string model)
    {
        if (_listInputs.Count > 4 || _loopValues.Count != 0 || _loopMemory.Count != 0) return null;
        var o = _obligations[index];
        string original = model;
        var values = new Dictionary<string, BigInteger>();
        var terms = new HashSet<string>();
        var bounds = new StringBuilder();
        var simple = new StringBuilder();
        var decisions = new List<(string Name, int Position, string Expected, string Actual)>();
        _filterChecks.TryGetValue(o.Prop.Smt, out var filter);
        string Read(string term)
        {
            if (term is not ("true" or "false")) terms.Add(term);
            return term;
        }
        BigInteger Number(string term) => term switch
        {
            "true" => 1, "false" => 0,
            _ => values.TryGetValue(term, out var n) ? n : throw new Unsupported("incomplete list model")
        };
        static string Text(BigInteger n) => n.ToString(CultureInfo.InvariantCulture);
        void Require(string test) => bounds.Append($"(assert {test})\n");
        void Prefer(string test) => simple.Append($"(assert {test})\n");

        Func<ListValueModel> Decimal(Val amount)
        {
            string term = Read(amount.Smt);
            Prefer(o.What == "overflows (decimal arithmetic)"
                ? $"(or (= {term} {MaxUnits}) (= {term} {Unit}))"
                : $"(and (>= {term} 0) (= (mod {term} {Unit}) 0))");
            return () => new("Decimal", ShowDecimal(Number(term)));
        }

        Func<ListValueModel> Element(Val item, string type, int limit)
        {
            if (item.Row is { Union: { } cases } union)
            {
                string tag = Read(cases.Tag.Smt);
                if (_decimalSums.Count != 0) Prefer($"(not {tag})");
                var amount = Decimal(union.Fields);
                return () => new("case", Number(tag).IsZero ? cases.First : cases.Second, [amount()]);
            }
            if (item.Row is { Members: { } members } record)
            {
                var fields = record.Layout.Fields;
                var readers = fields.Select(field =>
                {
                    Val value = members[field.Name];
                    if (value.List != null)
                        return Sequence(value.List, FunctionalTypes(field.Slot.RequireType())[0], limit, null);
                    if (field.Slot.Kind == 't') return StringField(value);
                    if (field.Slot.Number == NumberKind.Decimal) return Decimal(value);
                    return Integer(value, field.Slot, field.Slot.Type ?? (field.Slot.Signed ? "Int" : "UInt") + field.Slot.Bits);
                }).ToArray();
                return () => new("record", type, readers.Select(read => read()).ToArray(),
                    fields.Select(field => FieldShown(field.Name)).ToArray());
            }
            if (Primitive(type) == "String") return StringField(item);
            return item.Number == NumberKind.Decimal ? Decimal(item) : Integer(item, FunctionalScalar(type), type);
        }

        Func<ListValueModel> Integer(Val item, Slot slot, string type)
        {
            if (item.Number != NumberKind.Bits || item.Width > 64) throw new Unsupported("unsupported list scalar");
            string term = Read(item.Smt);
            Prefer($"(bvule {term} (_ bv2 {item.Width}))");
            return () =>
            {
                ulong raw = (ulong)Number(term);
                string value = type == "Boolean" ? (raw == 0 ? "false" : "true") :
                    slot.Signed ? Text(ConstantBits.SignExtend(raw, item.Width)) : Text(raw);
                return new(type, value);
            };
        }

        Func<ListValueModel> StringField(Val item)
        {
            string nil = Read(Smt.NullOf(item).Smt);
            var span = item.Span ?? throw new Unsupported("missing string field");
            string id = Read(span.Id!.Smt);
            string length = Read(span.Length.Smt);
            Require($"(or {nil} (bvule {length} (_ bv16 32)))");
            Prefer($"(and (not {nil}) (= {length} (_ bv0 32)))");
            var bytes = Enumerable.Range(0, 32).Select(k =>
                Read(_s.Name($"(str_byte {span.Id} (_ bv{k} 64))", 8).Smt)).ToArray();
            return () =>
            {
                if (!Number(nil).IsZero) return new("null", "null");
                var chars = new char[(int)Number(length)];
                for (int k = 0; k < chars.Length; k++)
                    chars[k] = (char)(int)(Number(bytes[2 * k]) + 256 * Number(bytes[2 * k + 1]));
                uint identity = (uint)Number(id);
                bool intern = _literalIds.Values.Any(lit => Number(lit.Smt) == identity);
                return ListValueModel.Text(new string(chars), identity, intern);
            };
        }

        Func<ListValueModel> Sequence(ListV list, string type, int limit, string? name)
        {
            string length = Read(list.Length.Smt);
            Require($"(bvule {length} (_ bv{limit} 32))");
            if (name != null)
            {
                var match = Regex.Match(original, @"\(" + Regex.Escape(length) + @"\s+(#x[0-9a-f]+|#b[01]+)\)");
                if (match.Success && Literal(match.Groups[1].Value) is BigInteger n && n <= limit)
                {
                    // An empty input is replayable even when the element
                    // type has no model. Keep that length in the new query.
                    if (n.IsZero)
                    {
                        Require($"(= {length} (_ bv0 32))");
                        return () => new("list", type, []);
                    }
                    Prefer($"(= {length} (_ bv{n} 32))");
                }
            }
            var readers = new List<Func<ListValueModel>>();
            for (int k = 0; k < limit; k++)
            {
                Val i = Smt.Const((ulong)k, 32);
                readers.Add(Element(list.At(i), type, limit));
                if (name != null && filter.Expected != null && ReferenceEquals(filter.Expected.At, list.At))
                    decisions.Add((name, k, Read(SelectedAt(filter.Expected, i).Smt), Read(SelectedAt(filter.Actual, i).Smt)));
            }
            return () => new("list", type, readers.Take((int)Number(length)).Select(get => get()).ToArray());
        }

        try
        {
            foreach (int limit in unitMapExample ? new[] { 1, 2, ExactItems } : new[] { 2, ExactItems })
            {
                terms.Clear();
                bounds.Clear();
                simple.Clear();
                decisions.Clear();
                var readers = _listInputs.ToDictionary(p => p.Key, p => _singleRows.Contains(p.Key)
                    ? Element(p.Value.List.At(ZeroIndex), p.Value.Element, limit)
                    : Sequence(p.Value.List, p.Value.Element, limit, p.Key));
                foreach (var name in readers.Keys)
                    if (_nullInputs.Contains(name)) Require($"(not {name}_null)");
                // Reuse the exact constraints that produced the witness,
                // including fold lengths and sampled text transformations.
                string defs = QuantifiedDefinitions(_s.Defs.ToString()) + witnessFacts + bounds;
                if (unitMapExample) defs = UnitMapInputs(defs);
                var script = new StringBuilder($"(set-option :produce-models true)\n(set-option :timeout {Math.Min(750, SolverTimeout.Milliseconds(seconds))})\n");
                script.Append(defs).Append($"(assert (and {o.Path.Smt} (not {o.Prop.Smt})))\n");
                string all = ModelTerms(inputs + " " + string.Join(" ", terms), index);
                for (int trial = 0; trial < 2; trial++)
                {
                    script.Append("(push)\n");
                    if (trial == 0) script.Append(simple);
                    string tactic = trial == 0 ? "(check-sat)" : "(check-sat-using (then simplify propagate-values solve-eqs smt))";
                    script.Append($"(echo \"#{trial}\")\n{tactic}\n(get-value ({all}))\n(pop)\n");
                }
                var answers = Solve(script.ToString(), [0, 1], null, out var error, models: [0, 1]);
                if (error != null) return null;
                string? candidate = answers[0].Answer == "sat" ? answers[0].Model : answers[1].Answer == "sat" ? answers[1].Model : null;
                if (candidate == null) continue;
                foreach (Match match in Regex.Matches(candidate, @"\(([\w$]+)\s+(true|false|#x[0-9a-f]+|#b[01]+|\(_ bv\d+ \d+\)|\(- \d+\)|\d+)\)"))
                {
                    string s = match.Groups[2].Value;
                    values[match.Groups[1].Value] = s switch
                    {
                        "true" => 1, "false" => 0,
                        _ when s.StartsWith("(- ") => -BigInteger.Parse(s[3..^1], CultureInfo.InvariantCulture),
                        _ => Literal(s) ?? BigInteger.Parse(s, CultureInfo.InvariantCulture)
                    };
                }
                var rows = readers.ToDictionary(p => p.Key, p => p.Value());
                string? difference = null;
                foreach (var (name, k, want, got) in decisions)
                {
                    if (Number(want) == Number(got) || filter.Subsequence && Number(want).IsZero) continue;
                    var item = rows[name].items![k];
                    string total = "";
                    if (item.kind == "record")
                        for (int j = 0; j < item.items!.Length; j++)
                        {
                            var field = item.items[j];
                            if (field.kind != "list" || !_decimalSums.Contains(name + "_f" + j)) continue;
                            var sum = field.items!.Sum(v => decimal.Parse(v.kind == "case" ? v.items![0].value : v.value, CultureInfo.InvariantCulture));
                            total += $" {item.fields![j]} total = {sum.ToString(CultureInfo.InvariantCulture)}m,";
                        }
                    difference = $"{InputName(name)}[{k}]{total} expected {(Number(want).IsZero ? "excluded" : "included")}, actual {(Number(got).IsZero ? "excluded" : "included")}";
                    break;
                }
                model = candidate;
                return new(rows, difference);
            }
        }
        catch (Exception ex) when (ex is Unsupported or IOException or UnauthorizedAccessException or
            System.ComponentModel.Win32Exception or OverflowException or FormatException)
        {
            // Optional presentation must not invalidate an existing finding.
        }
        return null;
    }
}
