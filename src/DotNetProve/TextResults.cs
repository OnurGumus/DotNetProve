using System.Globalization;
using System.Reflection.Metadata;
using System.Text;
using System.Text.Json;
using System.Text.RegularExpressions;

sealed partial class Proof
{
    const string EscapeData = "System.Uri::EscapeDataString(String)String";
    const string UnescapeData = "System.Uri::UnescapeDataString(String)String";
    const string ReplacePattern = "System.Text.RegularExpressions.Regex::Replace(String,String,String)String";
    const string TimedReplace = "System.Text.RegularExpressions.Regex::Replace(String,String,String,System.Text.RegularExpressions.RegexOptions,System.TimeSpan)String";
    const string CamelGetter = "System.Text.Json.JsonNamingPolicy::get_CamelCase()System.Text.Json.JsonNamingPolicy";
    const string UpperInvariant = "System.String::ToUpperInvariant()String";
    const string LowerInvariant = "System.String::ToLowerInvariant()String";
    const string ConvertName = "System.Text.Json.JsonNamingPolicy::ConvertName(String)String";
    static readonly Val CamelPolicy = Smt.Mixed with { Null = Cond.False };
    sealed record TextResult(string Key, string? Pattern, string? Replacement, RegexOptions Options, Val Input, Val Output, Cond Path);
    readonly List<TextResult> _frameworkText = [];
    // Exact calls participate in equality but need no witness sampling.
    readonly List<TextResult> _literalCasing = [];
    readonly HashSet<string> _transformIds = [];

    static bool TextReference(Module m, EntityHandle target, Callee call)
    {
        if (target.Kind != HandleKind.MemberReference || call.HasThis != (call.Key == ConvertName)) return false;
        var owner = m.R.GetMemberReference((MemberReferenceHandle)target).Parent;
        if (owner.Kind != HandleKind.TypeReference) return false;
        var scope = m.R.GetTypeReference((TypeReferenceHandle)owner).ResolutionScope;
        if (scope.Kind != HandleKind.AssemblyReference) return false;
        var assembly = m.R.GetAssemblyReference((AssemblyReferenceHandle)scope);
        var expected = call.Key switch
        {
            EscapeData or UnescapeData => typeof(Uri),
            ReplacePattern or TimedReplace or PatternMatch or PatternMatchWith => typeof(Regex),
            _ => typeof(JsonNamingPolicy)
        };
        var identity = expected.Assembly.GetName();
        if (call.Def != null && !World.SatisfiesReference(call.Def.M.R.GetAssemblyDefinition().GetAssemblyName(), identity))
            return false;
        return assembly.Culture.IsNil && (call.Key is (EscapeData or UnescapeData) && FrameworkTypeReference(m, owner, "System.Runtime")
            || m.R.StringComparer.Equals(assembly.Name, identity.Name!) &&
                assembly.GetAssemblyName().GetPublicKeyToken().AsSpan().SequenceEqual(identity.GetPublicKeyToken()));
    }

    bool InfiniteRegexTimeout(Module m, int token)
    {
        var h = System.Reflection.Metadata.Ecma335.MetadataTokens.EntityHandle(token);
        if (h.Kind != HandleKind.MemberReference || UsesZeroCore()) return false;
        var field = m.R.GetMemberReference((MemberReferenceHandle)h);
        if (!m.R.StringComparer.Equals(field.Name, "InfiniteMatchTimeout") ||
            field.Parent.Kind != HandleKind.TypeReference || m.TypeName(field.Parent) != typeof(Regex).FullName ||
            field.DecodeFieldSignature(new TypeText(m), null) != "System.TimeSpan") return false;
        var scope = m.R.GetTypeReference((TypeReferenceHandle)field.Parent).ResolutionScope;
        return scope.Kind == HandleKind.AssemblyReference &&
            World.SatisfiesReference(m.R.GetAssemblyReference((AssemblyReferenceHandle)scope).GetAssemblyName(), typeof(Regex).Assembly.GetName());
    }

    // Only enabling IgnoreCase needs the culture assumption. A minus
    // disables subsequent options until a plus enables them again.
    static bool EnablesIgnoreCase(string pattern)
    {
        for (int i = 0; i + 2 < pattern.Length; i++)
        {
            if (pattern[i] != '(' || pattern[i + 1] != '?') continue;
            bool enabled = true;
            for (int j = i + 2; j < pattern.Length; j++)
            {
                char flag = char.ToLowerInvariant(pattern[j]);
                if (flag is '+' or '-') enabled = flag == '+';
                else if (flag == 'i' && enabled) return true;
                else if (flag is not ('m' or 'n' or 's' or 'x' or 'i')) break;
            }
        }
        return false;
    }

    bool InvariantCasing(Callee call)
    {
        if (!call.HasThis || call.Key is not (UpperInvariant or LowerInvariant) || UsesZeroCore()) return false;
        RequireFrameworkMember(call);
        return true;
    }

    bool FrameworkStringResult(Module m, EntityHandle target, Callee call, State st, Frame f, int pc)
    {
        bool casing = InvariantCasing(call);
        if (call.Key is PatternMatch or PatternMatchWith && !UsesZeroCore() && TextReference(m, target, call))
            return MatchesPattern(call, st, f, pc);
        if (!casing && (call.Key is not (EscapeData or UnescapeData or ReplacePattern or TimedReplace or CamelGetter or ConvertName)
            || UsesZeroCore() || !TextReference(m, target, call))) return false;
        var stack = st.Stack;
        if (call.Key == ConvertName && !ReferenceEquals(stack[^2], CamelPolicy)) return false;
        if (_indices.Count != 0 || _mapping != 0 || _constructing != 0 || f.NoAlloc || f.NoOverflow || _rules != null)
            throw new Unsupported(Short(call.Key) + " in a repeated predicate, constructor, decision table or resource check");
        if (call.Key == CamelGetter)
        {
            stack.Add(CamelPolicy);
            return true;
        }
        Val Pop() { var v = stack[^1]; stack.RemoveAt(stack.Count - 1); return v; }
        string? pattern = null, replacement = null;
        bool regex = call.Key is ReplacePattern or TimedReplace;
        bool nonExpanding = false, cultureDependent = false;
        var options = RegexOptions.None;
        var conditions = new List<string>();
        if (regex)
        {
            if (call.Key == TimedReplace)
            {
                if (Pop().K != unchecked((ulong)Regex.InfiniteMatchTimeout.Ticks))
                    throw new Unsupported("Regex.Replace needs Regex.InfiniteMatchTimeout");
                if (Pop().K is not ulong flags ||
                    (flags & ~(ulong)(RegexOptions.CultureInvariant | RegexOptions.IgnoreCase | RegexOptions.Multiline |
                        RegexOptions.Singleline | RegexOptions.ExplicitCapture | RegexOptions.Compiled)) != 0)
                    throw new Unsupported("unsupported Regex.Replace options");
                options = (RegexOptions)flags;
            }
            else conditions.Add("the match finishes within the configured timeout");
            var repl = Pop();
            var pat = Pop();
            if (pat.IsNullLiteral || repl.IsNullLiteral)
            {
                StringThrows(st, Cond.False, "null pattern or replacement", f, pc, "System.ArgumentNullException");
                return true;
            }
            if (LiteralText(pat) is not { } p || LiteralText(repl) is not { } r)
                throw new Unsupported("Regex.Replace requires literal pattern and replacement strings");
            pattern = p;
            replacement = r;
            // Validate the pattern before looking at the input.
            try
            {
                var parsed = new Regex(p, options, Regex.InfiniteMatchTimeout);
                // Lookarounds and balancing groups can capture outside the
                // match. Unknown group numbers are literal replacement text.
                nonExpanding = r is "" or "$&" or "$0" ||
                    !p.Contains("(?", StringComparison.Ordinal) && r.Length == 2 && r[0] == '$' &&
                    r[1] is >= '1' and <= '9' && parsed.GetGroupNumbers().Contains(r[1] - '0');
                cultureDependent = !options.HasFlag(RegexOptions.CultureInvariant) &&
                    (options.HasFlag(RegexOptions.IgnoreCase) || EnablesIgnoreCase(p));
            }
            catch (RegexParseException e)
            {
                StringThrows(st, Cond.False, "invalid pattern in Regex.Replace", f, pc, e.GetType().FullName!);
                return true;
            }
        }
        Val input = Pop();
        Cond nil = Smt.NullOf(input);
        if (call.Key == ConvertName)
        {
            Pop();
            if (nil.K == true) { stack.Add(NullLiteral); return true; }
        }
        else
        {
            StringThrows(st, _s.Not(nil), Short(call.Key) + " with null input", f, pc,
                casing ? "System.NullReferenceException" : "System.ArgumentNullException");
            if (nil.K == true) return true;
        }
        string? transformed = null;
        if (nil.K == false && LiteralText(input) is { } text)
        {
            if (!regex) transformed = TransformText(call.Key, text);
            else if (!cultureDependent && text.Length <= 256 && pattern is { Length: <= 256 } &&
                replacement is { Length: <= 64 })
            {
                // The verifier's timeout is independent of the program's
                // configured timeout. A miss leaves the symbolic model intact.
                try
                {
                    var resultText = SampleRegex(pattern, options).Replace(text, replacement);
                    if (resultText.Length <= 256) transformed = resultText;
                }
                catch (RegexMatchTimeoutException) { }
            }
        }
        if (regex && transformed == null)
        {
            if (!nonExpanding) conditions.Add("the replacement fits in a string");
            if (cultureDependent) conditions.Add("the culture stays stable");
        }
        if (conditions.Count != 0)
            RuntimeContract(f, st, pc, "regex", "Regex.Replace contract", "Assumes " + string.Join(" and ", conditions) + ".");
        if (transformed != null)
        {
            var literal = ComputedLiteral(transformed);
            if (casing)
            {
                var exact = new TextResult(call.Key, pattern, replacement, options, input, literal, st.Path);
                ConstrainEqualText(st, exact, _frameworkText);
                _literalCasing.Add(exact);
            }
            stack.Add(literal);
            return true;
        }
        RequireExactWitness(Short(call.Key));
        var id = _s.Fresh("textResult" + _frameworkText.Count, 32);
        _transformIds.Add(id.Smt);
        var result = StringOf(id);
        var path = _s.And(st.Path, _s.Not(nil));
        _s.Defs.Append($"(assert (=> {st.Path.Smt} (= {Smt.NullOf(result).Smt} {nil.Smt})))\n");
        var source = Text(input, call.Key);
        var output = Text(result, call.Key);
        if (call.Key == EscapeData)
        {
            // UTF-8 uses up to three bytes per UTF-16 unit, or four per
            // surrogate pair. Percent encoding uses three ASCII units per byte.
            Val upper = _s.Binary("bvmul", _s.Resize(source.Length, 64, false), Smt.Const(9, 64));
            var fits = _s.Compare("bvule", upper, Smt.Const(StorageLimits.ConcatLimit(nativeWidth), 64));
            RuntimeContract(f, st.Fork(pc, _s.And(path, _s.Not(fits))), pc, "uri", "Uri.EscapeDataString capacity",
                "The escaped output fits in a .NET string.");
            var bounded = _s.And(_s.Compare("bvule", source.Length, output.Length),
                _s.Compare("bvule", _s.Resize(output.Length, 64, false), upper));
            _s.Defs.Append($"(assert (=> {path.Smt} {bounded.Smt}))\n");
            // Project an unconstrained byte into the URI alphabet. Every
            // allowed ASCII character is a fixed point. The high byte of
            // every UTF-16 code unit is zero, even for a symbolic index.
            _constantMem[output.Mem] = _s.MemFn($"(let ((b (str_byte {id.Smt} a))) " +
                "(ite (= ((_ extract 0 0) a) #b1) #x00 (ite (or (and (bvuge b #x30) (bvule b #x39)) " +
                "(and (bvuge b #x41) (bvule b #x5a)) (and (bvuge b #x61) (bvule b #x7a)) " +
                "(= b #x2d) (= b #x2e) (= b #x5f) (= b #x7e)) b #x25)))");
        }
        else if (call.Key == ConvertName || casing)
            _s.Defs.Append($"(assert (=> {path.Smt} (= {source.Length.Smt} {output.Length.Smt})))\n");
        if (nonExpanding || call.Key == UnescapeData)
            _s.Defs.Append($"(assert (=> {path.Smt} (bvule {output.Length.Smt} {source.Length.Smt})))\n");
        if (call.Key == UnescapeData)
            foreach (var escaped in _frameworkText)
                if (escaped.Key == EscapeData && escaped.Output.Span == source)
                    RoundTripText(st, f, escaped.Input.Span!, output, _s.And(escaped.Path, path));
        var current = new TextResult(call.Key, pattern, replacement, options, input, result, path);
        ConstrainEqualText(st, current, _frameworkText);
        if (casing) ConstrainEqualText(st, current, _literalCasing);
        _frameworkText.Add(current);
        stack.Add(result);
        return true;
    }

    // Both UTF-8 and URI escaping preserve UTF-16 code units except
    // for unpaired surrogates, each replaced with a single U+FFFD.
    void RoundTripText(State st, Frame f, SpanV source, SpanV output, Cond path)
    {
        var sameLength = _s.Compare("=", source.Length, output.Length);
        var contents = Quantify(ZeroIndex, source.Length, st, f, false, false, (i, _) =>
        {
            var (unit, _, pair, tail, surrogate) = Utf16At(st, source, i);
            var lone = _s.And(surrogate, _s.Not(_s.Or(pair, tail)));
            var expected = _s.Ite(lone, Smt.Const(0xfffd, 32), unit);
            return _s.Compare("=", expected, _s.Resize(ElementOf(st, output, i), 32, false));
        });
        _s.Defs.Append($"(assert (=> {path.Smt} (and {sameLength.Smt} {contents.Smt})))\n");
    }

    void ConstrainEqualText(State st, TextResult current, List<TextResult> previous)
    {
        foreach (var earlier in previous)
        {
            if (earlier.Key != current.Key || earlier.Options != current.Options ||
                earlier.Pattern != current.Pattern || earlier.Replacement != current.Replacement) continue;
            var both = _s.And(current.Path, earlier.Path);
            var same = _s.And(both, StringsEqual(earlier.Input, current.Input, st.Mem, both));
            // Equal escape inputs require equal output contents. Both
            // symbolic outputs have text classes, so this implication
            // needs no extra witness to a difference on unrelated paths.
            var equal = _compareMutation && current.Key == EscapeData
                ? new Cond($"(= (str_cls {earlier.Output.Span!.Id!.Smt}) (str_cls {current.Output.Span!.Id!.Smt}))", null)
                : StringsEqual(earlier.Output, current.Output, st.Mem, same);
            _s.Defs.Append($"(assert (=> {same.Smt} {equal.Smt}))\n");
        }
    }

    Val ComputedLiteral(string transformed)
    {
        // A computed string may have the same contents as an interned
        // literal without sharing its identity. Keep the literal's bytes
        // but give the result its own symbol, including after a store.
        var literal = LiteralString(transformed);
        var literalId = StringIdOf(literal)!;
        var computed = _s.Fresh("transformedLiteral" + _transformIds.Count, 32);
        _transformIds.Add(computed.Smt);
        _s.Defs.Append($"(assert (and (not (= {computed.Smt} (_ bv0 32))) (= (str_cls {computed.Smt}) (str_cls {literalId.Smt}))))\n");
        return literal with { Span = literal.Span! with { Id = computed } };
    }

    static Regex SampleRegex(string pattern, RegexOptions options) =>
        new(pattern, options & ~RegexOptions.Compiled, TimeSpan.FromMilliseconds(25));

    static string TransformText(string key, string text) => key switch
    {
        EscapeData => Uri.EscapeDataString(text),
        UnescapeData => Uri.UnescapeDataString(text),
        UpperInvariant => text.ToUpperInvariant(),
        LowerInvariant => text.ToLowerInvariant(),
        ConvertName => JsonNamingPolicy.CamelCase.ConvertName(text),
        _ => throw new Unsupported("unsupported text transformation")
    };

    // A model of a length bound or of a non-null return need not be a
    // real execution. Recheck against concrete input/output pairs or
    // paths that avoid these calls. A miss cannot establish a proof.
    string? ConfirmTextResult(int index, string defs, int seconds, string inputs, string model,
        out List<string> sampledTexts, out string witnessFacts)
    {
        var facts = new StringBuilder();
        var examples = new List<string>();
        sampledTexts = examples;
        int regexExamples = FrameworkSamples(facts, examples, model);
        string quantified = QuantifiedDefinitions(defs);
        var obligation = _obligations[index];
        string question = obligation.Path.Smt + " " + obligation.Prop.Smt;
        foreach (var split in RelevantSplits(quantified, question + FrameworkInputs()))
        {
            string match = SplitSamples(split, facts, examples);
            facts.Append($"(assert {match})\n");
        }
        witnessFacts = facts.ToString();
        if (witnessFacts.Length == 0) return model;
        if (examples.Count != 0)
            inputs += " " + string.Join(" ", Enumerable.Range(0, examples.Count).Select(i => $"sampleInput{i}"));
        // Confirmation pins every input and output byte. Multiple fields
        // can each contribute a valid and an invalid parse. Allow one
        // second per pair, retaining the small retry for ordinary calls.
        int cap = Math.Clamp(regexExamples / 2, 3, 15);
        // A helper contract can leave the other arguments arbitrarily
        // large. Prefer a witness that fits in the displayed preview.
        if (_stringInputs.Count > 1 && _frameworkText.Any(c => c.Key == EscapeData &&
            c.Input.Span?.Id is { } id && !_stringInputs.Contains(id.Smt)))
        {
            string small = string.Concat(_stringInputs.Select(n => $"(assert (bvule (str_len {n}) (_ bv16 32)))\n"));
            var probe = Ask(quantified + witnessFacts + small, [index], "(check-sat)", 1, inputs, out var failed);
            if (failed != null) throw new Unsupported(failed);
            if (probe[index].Answer == "sat")
            {
                witnessFacts += small;
                return probe[index].Model;
            }
        }
        var retry = Ask(quantified + witnessFacts, [index], "(check-sat)",
            seconds == 0 ? cap : Math.Min(seconds, cap), inputs, out var error);
        if (error != null) throw new Unsupported(error);
        return retry[index].Answer == "sat" ? retry[index].Model : null;
    }

    // Pin the producers of transformed text in the same query as their
    // consumers. These restrictions can confirm a witness, never a proof.
    string FrameworkInputs() => string.Concat(_frameworkText.Select(c => $" {c.Input.Span?.Id?.Smt} {c.Path.Smt}"));

    int FrameworkSamples(StringBuilder facts, List<string> examples, string model)
    {
        // Reserve the original 32 slots for the first date in each format
        // and invalid inputs. Extra dates must not crowd out later calls.
        if (HasDecoding) DecodingSamples(facts);
        int start = examples.Count;
        int regexLimit = start + 48;
        int extraDates = 16;
        int remainingUnits = 4096;
        // The retry must also respect the restrictions on partial contracts.
        foreach (var summary in _textSummaries)
            facts.Append($"(assert (not {summary.Path.Smt}))\n");
        foreach (var call in _frameworkText.Where(c => c.Key is ReplacePattern or TimedReplace))
            RegexSamples(call);
        int regexExamples = examples.Count - start;
        foreach (var call in _frameworkText.Where(c => c.Key is not (ReplacePattern or TimedReplace)))
            Samples(call.Path, call.Input.Span,
                text => Exact(call.Output.Span!.Id!.Smt, TransformText(call.Key, text)),
                call.Key == EscapeData ? call.Output.Span!.Id!.Smt : null, call.Key is UpperInvariant or LowerInvariant);
        foreach (var call in _utf8Results)
            Samples(call.Path, call.Source, text =>
            {
                var bytes = Encoding.UTF8.GetBytes(text);
                facts.Append($" (= {call.Length.Smt} (_ bv{bytes.Length} 32))");
                for (int i = 0; i < bytes.Length; i++)
                    facts.Append($" (= ({call.Bytes} (_ bv{i} 64)) (_ bv{bytes[i]} 8))");
            });
        if (HasDecoding || examples.Count != 0 || _splits.Count != 0)
        {
            // Do not let a separate, unconstrained parse supply the witness.
            foreach (var parse in _parses)
                if (LiteralText(parse.Input) == null && !_utf8Reads.Any(c => c.Result == parse.Input.Span)
                    && !_frameworkText.Any(c => c.Pattern != null && c.Output.Span == parse.Input.Span))
                    facts.Append($"(assert (not {parse.Path.Smt}))\n");
        }
        return regexExamples;

        void FinishSample(int n, string source, StringBuilder choices)
        {
            facts.Append($"))\n(define-fun sampleInput{n} () (_ BitVec 32) (ite sample{n} {source} (_ bv0 32)))\n");
            choices.Append($" sample{n}");
        }

        void RegexSamples(TextResult call)
        {
            var choices = new StringBuilder();
            // Bound both matcher work and the size of the concrete retry.
            // A missed sample can only leave a counterexample unconfirmed.
            if (call.Input.Span?.Id?.Smt is string source && _stringsOf.TryGetValue(source, out var original)
                && original.Span == call.Input.Span && call.Pattern is { Length: <= 256 } pattern
                && call.Replacement is { Length: <= 64 } replacement && examples.Count < regexLimit)
            {
                var parses = _parses.Where(p => p.Input.Span == call.Output.Span).ToList();
                var samples = new HashSet<string> { "0" };
                if (parses.Count == 0)
                {
                    samples.Add("A");
                    // Exercise both a delimiter and a delimiter-free input
                    // when the transformed text feeds a split.
                    foreach (var split in _splits.Values.Where(s => s.Input.Span == call.Output.Span).Take(8))
                    {
                        samples.Add("");
                        samples.Add($"a{(char)(split.Separator.K ?? '.')}b");
                    }
                }
                var date = new DateTimeOffset(2001, 2, 3, 4, 5, 6, TimeSpan.Zero);
                foreach (var parse in parses)
                    foreach (string format in parse.Format.Patterns.Split('|'))
                    {
                        // Swapping two successful parses needs distinct instants.
                        samples.Add(date.ToString(format, CultureInfo.InvariantCulture));
                        if (extraDates > 0 && samples.Add(date.AddDays(1).ToString(format, CultureInfo.InvariantCulture)))
                            extraDates--;
                    }
                var regex = SampleRegex(pattern, call.Options);
                foreach (string text in samples)
                {
                    if (examples.Count >= regexLimit) break;
                    string result;
                    try { result = regex.Replace(text, replacement); }
                    catch (RegexMatchTimeoutException) { continue; }
                    if (result.Length > 64) continue;
                    int n = examples.Count;
                    examples.Add(text);
                    facts.Append($"(define-fun sample{n} () Bool (and {call.Path.Smt}");
                    Exact(source, text);
                    Exact(call.Output.Span!.Id!.Smt, result);
                    PinParses(facts, call.Output.Span, result);
                    FinishSample(n, source, choices);
                }
            }
            facts.Append($"(assert (or (not {call.Path.Smt}){choices}))\n");
        }

        int? ModelLength(string id, int limit)
        {
            var match = Regex.Match(model, $@"\(\(str_len\s+{Regex.Escape(id)}\)\s+(#x[0-9a-f]+|#b[01]+)\)");
            return match.Success && Literal(match.Groups[1].Value) is { } length && length >= 0 && length <= limit
                ? (int)length : null;
        }

        void Samples(Cond path, SpanV? span, Action<string> output, string? escaped = null, bool casing = false)
        {
            // A helper's result can be equal by value to an input without
            // sharing its id. Pin its own bytes and let the contract carry
            // equality back to the caller, only on paths where it holds.
            if (span?.Id?.Smt is not string source || !_stringsOf.TryGetValue(source, out var original)
                || original.Span != span)
            {
                facts.Append($"(assert (not {path.Smt}))\n");
                return;
            }
            // Try the escaped length in the model. These characters produce
            // nine, three and one ASCII units respectively. Recompute and pin
            // the actual output, with a size limit across all calls.
            string extra = "";
            int limit = Math.Min(1024, remainingUnits);
            string? candidate = null;
            if (escaped != null && ModelLength(escaped, limit) is int size && size > 9)
            {
                remainingUnits -= size;
                candidate = new string('漢', size / 9) + new string('/', size % 9 / 3) + new string('a', size % 3);
            }
            // Invariant casing preserves length. Try one exact input beyond
            // the short samples and pin the real transformation below.
            else if (casing && ModelLength(source, limit) is int count && count > 32)
            {
                remainingUnits -= count;
                candidate = new string('A', count);
            }
            if (candidate is { } sample)
            {
                int n = examples.Count;
                examples.Add(sample);
                facts.Append($"(define-fun sample{n} () Bool (and {path.Smt}");
                Exact(source, sample);
                output(sample);
                facts.Append($"))\n(define-fun sampleInput{n} () (_ BitVec 32) (ite sample{n} {source} (_ bv0 32)))\n");
                extra = $" sample{n}";
            }
            // A long or missing model input need not be the shortest witness.
            facts.Append($"(assert (or (not {path.Smt}){extra}");
            var lengths = new SortedSet<int> { 0, 1 };
            if (ModelLength(source, 32) is int length) lengths.Add(length);
            foreach (int n in lengths)
                foreach (char c in "漢A/a")
                {
                    string text = new(c, n);
                    facts.Append(" (and ");
                    Exact(source, text);
                    output(text);
                    facts.Append(')');
                    if (n == 0) break;
                }
            // A swapped argument may have to match a discriminator
            // literal before the validator can return a wrong value.
            if (escaped != null && _mutationTrial && !_compareMutation && _stringInputs.Count > 1)
                foreach (var literal in _texts.Values.Where(s => s.Length is > 1 and <= 8).Distinct().Take(4))
                {
                    facts.Append(" (and ");
                    Exact(source, literal);
                    output(literal);
                    facts.Append(')');
                }
            facts.Append("))\n");
        }

        void Exact(string id, string text) => ExactText(facts, id, text);
    }

    void PinParses(StringBuilder facts, SpanV output, string result)
    {
        // Equal parse results alone do not imply that a given
        // string parses. Pin success, the instant and the offset.
        foreach (var parse in _parses.Where(p => p.Input.Span == output))
        {
            bool ok = parse.Format.TryParse(result, out var value);
            facts.Append($" (=> {parse.Path.Smt} ");
            if (ok)
                facts.Append($"(and {parse.Success.Smt} (= {parse.Time.Smt} {OffsetConstant(value).Smt}) " +
                    $"(= {OffsetOf(parse.Time).Smt} {Smt.Const(unchecked((ulong)value.Offset.Ticks), 64).Smt}))");
            else facts.Append($"(not {parse.Success.Smt})");
            facts.Append(')');
        }
    }

    static void ExactText(StringBuilder facts, string id, string text)
    {
        facts.Append($" (= (str_len {id}) (_ bv{text.Length} 32))");
        int i = 0;
        foreach (char c in text)
        {
            facts.Append($" (= (str_byte {id} (_ bv{i++} 64)) (_ bv{c & 255} 8))");
            facts.Append($" (= (str_byte {id} (_ bv{i++} 64)) (_ bv{c >> 8} 8))");
        }
    }
}
