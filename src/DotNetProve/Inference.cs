using System.Numerics;
using System.Reflection;
using System.Reflection.Metadata;
using System.Text;
using System.Text.RegularExpressions;

sealed record ContractSuggestion(string[] Lines);

sealed partial class Proof
{
    // Keep the candidate language small. These are source expressions
    // evaluated at entry. Discovery omits the receiver from source expressions.
    public static bool CanInfer(Module m, MethodDefinitionHandle h, bool discovery = false)
    {
        var md = m.R.GetMethodDefinition(h);
        if (md.RelativeVirtualAddress == 0 || (!discovery && !md.Attributes.HasFlag(MethodAttributes.Static))
            || md.Attributes.HasFlag(MethodAttributes.SpecialName) || md.GetGenericParameters().Count != 0
            || m.R.GetTypeDefinition(md.GetDeclaringType()).GetGenericParameters().Count != 0
            || m.HasAttribute(h, "CompilerGeneratedAttribute") || m.R.GetString(md.Name).IndexOfAny(['<', '@']) >= 0
            || m.TypeName(md.GetDeclaringType()) == "Prove") return false;
        var sig = md.DecodeSignature(new TypeText(m), null);
        return (sig.ReturnType is "Int32" or "Int64" or "UInt32" or "UInt64" or "Boolean" || discovery && sig.ReturnType == "Void")
            && sig.ParameterTypes.Length <= 4
            && sig.ParameterTypes.All(p => p is "Int32" or "Int64" or "UInt32" or "UInt64" or "Boolean" or "Int32[]" or "Int64[]" or "Byte[]"
                || discovery && p == "String")
            && sig.ParameterTypes.Count(p => p.EndsWith("[]", StringComparison.Ordinal)) <= 1;
    }

    sealed class InferenceData(List<string> names, Val[] args, MethodSignature<string> signature, Val? contractResult, bool discovery)
    {
        public readonly bool Discovery = discovery;
        public readonly List<string> Names = names;
        public readonly Val[] Args = args;
        public readonly string Type = signature.ReturnType;
        public readonly MethodSignature<string> Signature = signature;
        public readonly Val? ContractResult = contractResult;
        public List<Return>? Returns;
        public bool HasEnsures;
        public readonly HashSet<(string Op, Val A, Val B)> Arithmetic = new();
        public readonly HashSet<long> Constants = [0, 1, -1];
        public void Observe(string op, Val a, Val b)
        {
            if (Arithmetic.Count < 12 && a.Width is 32 or 64 && b.Width == a.Width &&
                op is "bvadd" or "bvsub" or "bvmul" or "bvsdiv" or "bvsrem")
                Arithmetic.Add((op, a, b));
        }
    }
    InferenceData? _inference;

    // The metadata name omits source escapes. Keep this independent of the
    // compiler packages so the editor and CLI render identical suggestions.
    static readonly HashSet<string> CsKeywords = new(("""
        abstract as base bool break byte case catch char checked class const continue decimal default delegate do
        double else enum event explicit extern false finally fixed float for foreach goto if implicit in int
        interface internal is lock long namespace new null object operator out override params private protected
        public readonly ref return sbyte sealed short sizeof stackalloc static string struct switch this throw
        true try typeof uint ulong unchecked unsafe ushort using virtual void volatile while
        __arglist __makeref __reftype __refvalue
        """).Split((char[]?)null, StringSplitOptions.RemoveEmptyEntries), StringComparer.Ordinal);

    static readonly HashSet<string> FsKeywords = new(("""
        abstract and as assert base begin class default delegate do done downcast downto elif else end exception
        extern false finally fixed for fun function global if in inherit inline interface internal lazy let match
        member module mutable namespace new null of open or override private public rec return sig static struct
        then to true try type upcast use val void when while with yield atomic break checked component const
        constraint constructor continue eager event external functor include method mixin object parallel
        process protected pure sealed tailcall trait virtual volatile _
        """).Split((char[]?)null, StringSplitOptions.RemoveEmptyEntries), StringComparer.Ordinal);

    static string SourceName(string name, bool fs) => fs
        ? FsKeywords.Contains(name) ? "``" + name + "``" : name
        : CsKeywords.Contains(name) ? "@" + name : name;

    // A template only proposes a formula. The actual obligations, including
    // exceptions, checked operations and existing contracts, decide its validity.
    sealed record Candidate(string Text, string Term, int Priority = 0, bool NullOnly = false, string? OperandName = null);
    sealed record Operand(string Text, Val Value);

    public ContractSuggestion? SuggestContracts(bool proved, bool includeNullChecks)
    {
        var data = _inference;
        if (data?.Returns is not { Count: > 0 and <= 24 } || Bound != null || AliasCases != 1
            || _s.Quantifiers.Count != 0 || _s.MixedTheory || _loopValues.Count != 0 || _loopMemory.Count != 0
            || _obligations.Count > 100 || data.Names.Any(n => !Regex.IsMatch(n, @"^[A-Za-z_][A-Za-z_0-9]*$"))
            || data.Names.Contains("Contract") || _code.IsFSharp && data.Names.Any(n => n is "int64" or "not" or "isNull" or "System")
            || data.Names.Distinct().Count() != data.Names.Count || Relies.Contains(_self))
            return null;
        try { return Infer(data, data.Returns, proved, includeNullChecks); }
        catch (Unsupported) { return null; } // Optional queries never change the original verdict.
    }

    ContractSuggestion? Infer(InferenceData data, List<Return> returns, bool proved, bool includeNullChecks)
    {
        bool fs = _code.IsFSharp;
        string eq = fs ? "=" : "==", ne = fs ? "<>" : "!=";
        int width = data.Type == "Int64" ? 64 : 32;
        string type = data.Type == "Boolean" ? "bool" : width == 32 ? "int" : fs ? "int64" : "long";
        string result = $"Contract.Result<{type}>()";
        static BigInteger Min(int bits) => -(BigInteger.One << (bits - 1));
        static BigInteger Max(int bits) => (BigInteger.One << (bits - 1)) - 1;
        static string Bv(BigInteger k, int bits) => $"(_ bv{k & ((BigInteger.One << bits) - 1)} {bits})";
        string Number(BigInteger k, int bits)
        {
            string t = fs ? $"System.Int{bits}" : bits == 32 ? "int" : "long";
            if (k == Min(bits)) return t + ".MinValue";
            if (k == Max(bits)) return t + ".MaxValue";
            return k.ToString(System.Globalization.CultureInfo.InvariantCulture) + (bits == 64 ? "L" : "");
        }
        static string And(IEnumerable<string> xs) => "(and true " + string.Join(" ", xs) + ")";
        static string Or(IEnumerable<string> xs) => "(or false " + string.Join(" ", xs) + ")";
        var terms = data.Args.Select((v, i) => new Operand(SourceName(data.Names[i], fs), v)).ToArray();
        var ints = terms.Where((_, i) => data.Signature.ParameterTypes[i] is "Int32" or "Int64").ToArray();
        var guards = new List<Candidate>();
        var posts = new List<Candidate>();
        void Guard(string text, string term) => guards.Add(new(text, term));
        void Post(string text, Func<string, string> prop, int priority = 0, string? operandName = null)
        {
            if (data.HasEnsures || data.Type is "UInt32" or "UInt64" or "Void") return;
            // Ask for a violating path, never just one satisfying return.
            posts.Add(new(text, Or(returns.Select(r => $"(and {r.Path.Smt} (not {prop(r.RequireValue().Smt)}))")), priority, OperandName: operandName));
        }
        void BoundGuard(Operand x, BigInteger k, bool lower)
        {
            int bits = x.Value.Width;
            if (k <= Min(bits) || k >= Max(bits)) return;
            string text = lower && k == Min(bits) + 1 ? $"> {Number(k - 1, bits)}"
                : !lower && k == Max(bits) - 1 ? $"< {Number(k + 1, bits)}"
                : $"{(lower ? ">=" : "<=")} {Number(k, bits)}";
            Guard($"{x.Text} {text}", $"({(lower ? "bvsge" : "bvsle")} {x.Value.Smt} {Bv(k, bits)})");
        }
        foreach (var a in terms.Where(t => t.Value.Span != null))
        {
            string len = a.Value.Span!.Length.Smt, present = $"(not {Smt.NullOf(a.Value).Smt})";
            string nonNull = fs ? $"not (isNull {a.Text})" : $"{a.Text} != null";
            string prefix = a.Value.Null == null ? "" : nonNull + " && ";
            if (prefix.Length > 0) guards.Add(new(nonNull, present, NullOnly: true));
            foreach (var i in ints.Where(t => t.Value.Width == 32))
                Guard($"{prefix}{i.Text} >= 0 && {i.Text} < {a.Text}.Length",
                    $"(and {present} (bvult {i.Value.Smt} {len}))");
            if (data.Discovery)
            {
                // Length is safe to read only on paths where the input exists.
                // Include that obligation even for an unconditional postcondition.
                if (data.Type == "Int32")
                {
                    Post($"{result} {eq} {a.Text}.Length", r => $"(and {present} (= {r} {len}))");
                    Post($"{result} < {a.Text}.Length", r => $"(and {present} (bvslt {r} {len}))", 1, a.Text);
                    Post($"{result} <= {a.Text}.Length", r => $"(and {present} (bvsle {r} {len}))", 1, a.Text);
                }
                foreach (var i in ints.Where(t => t.Value.Width == 32))
                {
                    Guard($"{prefix}{i.Text} >= 0 && {i.Text} <= {a.Text}.Length",
                        $"(and {present} (bvule {i.Value.Smt} {len}))");
                    foreach (var count in ints.Where(t => t != i && t.Value.Width == 32))
                    {
                        // Subtract only after checking the start. The subtraction
                        // cannot wrap even for a malicious start/count pair.
                        string range = $"{prefix}{i.Text} >= 0 && {count.Text} >= 0 && {count.Text} <= {a.Text}.Length - {i.Text}";
                        Guard(range, $"(and {present} (bvule {i.Value.Smt} {len}) (bvule {count.Value.Smt} (bvsub {len} {i.Value.Smt})))");
                    }
                }
            }
            foreach (long k in data.Constants.Where(n => n >= 0 && n < int.MaxValue))
                Guard($"{prefix}{a.Text}.Length > {k}", $"(and {present} (bvsgt {len} {Bv(k, 32)}))");
        }
        foreach (var x in ints)
        {
            var v = x.Value;
            int w = v.Width;
            Guard($"{x.Text} {ne} {Number(0, w)}", $"(not (= {v.Smt} {Bv(0, w)}))");
            Guard($"{x.Text} {ne} {Number(Min(w), w)}", $"(not (= {v.Smt} {Bv(Min(w), w)}))");
            BoundGuard(x, Max(w) - 1, false);
            foreach (long k in data.Constants.Where(n => n >= Min(w) && n <= Max(w)))
            {
                BoundGuard(x, k, true);
                BoundGuard(x, k, false);
            }
        }

        if (data.Discovery)
        {
            for (int i = 0; i < ints.Length; i++)
            for (int j = i + 1; j < ints.Length; j++)
            {
                var a = ints[i];
                var b = ints[j];
                if (a.Value.Width != b.Value.Width) continue;
                foreach (var (symbol, cmp) in new[] { (eq, "="), ("<", "bvslt"), (">", "bvsgt"), ("<=", "bvsle"), (">=", "bvsge"), (ne, "distinct") })
                {
                    string text = $"{a.Text} {symbol} {b.Text}";
                    string predicate = $"({cmp} {a.Value.Smt} {b.Value.Smt})";
                    if (!proved) Guard(text, predicate);
                    if (data.Type == "Boolean")
                        Post($"{result} {eq} ({text})", r => $"(= (not (= {r} {Bv(0, 32)})) {predicate})");
                }
            }
        }

        Operand? Source(Val value) => value.K is ulong k
            ? new(Number(ConstantBits.SignExtend(k, value.Width), value.Width), value)
            : ints.FirstOrDefault(x => x.Value.Smt == value.Smt && x.Value.Width == value.Width);
        foreach (var (op, a, b) in data.Arithmetic)
        {
            var left = Source(a);
            var right = Source(b);
            if (left == null || right == null) continue;
            int w = a.Width;
            string symbol = op switch { "bvadd" => "+", "bvsub" => "-", "bvmul" => "*", "bvsdiv" => "/", _ => "%" };
            string expression = $"{left.Text} {symbol} {right.Text}";
            string term = $"({op} {a.Smt} {b.Smt})";
            string valid;
            if (op is "bvsdiv" or "bvsrem")
            {
                string overflow = $"(not (and (= {a.Smt} {Bv(Min(w), w)}) (= {b.Smt} {Bv(-1, w)})))";
                valid = $"(and (not (= {b.Smt} {Bv(0, w)})) {overflow})";
                if (a.K == null && b.K == null)
                    Guard($"({left.Text} {ne} {Number(Min(w), w)} || {right.Text} {ne} {Number(-1, w)})", overflow);
            }
            else
            {
                string Wide(string v) => $"((_ sign_extend {w}) {v})";
                string exact = $"({op} {Wide(a.Smt)} {Wide(b.Smt)})";
                valid = $"(= {Wide(term)} {exact})";
                if (a.K == null && b.K == null && w == 32)
                {
                    string Cast(string n) => fs ? $"int64 {n}" : $"(long){n}";
                    string wide = $"{Cast(left.Text)} {symbol} {Cast(right.Text)}";
                    Guard($"{wide} >= {Number(Min(w), 64)} && {wide} <= {Number(Max(w), 64)}", valid);
                }
                else if ((a.K ?? b.K) is ulong constant)
                {
                    var x = a.K == null ? left : right;
                    BigInteger k = ConstantBits.SignExtend(constant, w);
                    if (op == "bvmul" && k != 0)
                    {
                        BoundGuard(x, (k > 0 ? Min(w) : Max(w)) / k, true);
                        BoundGuard(x, (k > 0 ? Max(w) : Min(w)) / k, false);
                    }
                    else if (op == "bvsub" && a.K != null)
                    {
                        BoundGuard(x, k - Max(w), true);
                        BoundGuard(x, k - Min(w), false);
                    }
                    else if (op != "bvmul")
                    {
                        BigInteger delta = op == "bvadd" ? k : -k;
                        BoundGuard(x, Min(w) - delta, true);
                        BoundGuard(x, Max(w) - delta, false);
                    }
                }
            }
            if (data.Type != "Boolean" && w == width)
                Post($"{result} {eq} {expression}", r => $"(and {valid} (= {r} {term}))");
        }

        if (data.Type == "Boolean")
        {
            foreach (bool truth in new[] { true, false })
                Post($"{result} {eq} {(truth ? "true" : "false")}", r => $"(= {r} {Bv(truth ? 1 : 0, 32)})");
            // Necessary conditions for a positive decision. A method that
            // always denies must not appear to enforce every policy.
            if (data.Discovery && data.Signature.ParameterTypes.All(t => t == "Boolean"))
            {
                string denied = fs ? $"not ({result})" : "!" + result;
                foreach (var x in terms)
                foreach (bool required in new[] { true, false })
                {
                    string condition = required ? x.Text : (fs ? "not " : "!") + x.Text;
                    Post($"{denied} || {condition}",
                        r => $"(or (= {r} {Bv(0, 32)}) (= {x.Value.Smt} {Bv(required ? 1 : 0, 32)}))", 4);
                }
            }
            foreach (var x in ints)
                foreach (var (symbol, cmp) in new[] { (">", "bvsgt"), (">=", "bvsge"), ("<", "bvslt"), ("<=", "bvsle"), (eq, "=") })
                    Post($"{result} {eq} ({x.Text} {symbol} {Number(0, x.Value.Width)})",
                        r => $"(= (not (= {r} {Bv(0, 32)})) ({cmp} {x.Value.Smt} {Bv(0, x.Value.Width)}))");
        }
        else
        {
            foreach (var x in ints.Where(x => x.Value.Width == width))
            {
                Post($"{result} {eq} {x.Text}", r => $"(= {r} {x.Value.Smt})");
                if (data.Discovery)
                {
                    Post($"{result} > {x.Text}", r => $"(bvsgt {r} {x.Value.Smt})", 1, x.Text);
                    Post($"{result} < {x.Text}", r => $"(bvslt {r} {x.Value.Smt})", 1, x.Text);
                }
                Post($"{result} >= {x.Text}", r => $"(bvsge {r} {x.Value.Smt})", 1, x.Text);
                Post($"{result} <= {x.Text}", r => $"(bvsle {r} {x.Value.Smt})", 1, x.Text);
            }
            foreach (var k in data.Constants.Where(k => k >= Min(width) && k <= Max(width)).Order())
            {
                string lit = Bv(k, width), n = Number(k, width);
                Post($"{result} {eq} {n}", r => $"(= {r} {lit})");
                if (k > Min(width)) Post($"{result} >= {n}", r => $"(bvsge {r} {lit})", 2);
                if (k < Max(width)) Post($"{result} <= {n}", r => $"(bvsle {r} {lit})", 3);
            }
        }

        // Keep inference separate from the original solver responses. A
        // failed proof must still fail, even if a stronger contract would work.
        // The postcondition pass introduces a fresh Result for each return.
        // Bind it to the actual value before identifying successful inputs.
        string returned = Or(returns.Select(r => data.ContractResult is { } value
            ? $"(and {r.Path.Smt} (= {value.Smt} {r.RequireValue().Smt}))" : r.Path.Smt));
        string defined = DefinedExecution().Smt;
        string good = $"(and {returned} {defined})";
        string defs = _s.Defs.ToString();
        string[] AskFacts(IEnumerable<string> terms)
        {
            var script = new StringBuilder("(set-option :timeout 150)\n").Append(defs);
            var indices = new List<int>();
            foreach (string term in terms)
            {
                int i = indices.Count;
                indices.Add(i);
                script.Append($"(push)\n(assert {term})\n(echo \"#{i}\")\n(check-sat)\n(pop)\n");
            }
            if (indices.Count == 0) return [];
            var answers = Solve(script.ToString(), indices, null, out string? failure);
            if (failure != null) throw new Unsupported(failure);
            return indices.Select(i => answers[i].Answer).ToArray();
        }

        var selected = new List<Candidate>();
        if (!proved)
        {
            // Prefer guards that keep every successful execution. Check
            // sufficiency against all failing paths, then remove redundancy.
            var choices = guards.DistinctBy(g => g.Text).ToList();
            var needed = AskFacts(choices.Select(g => $"(and {good} (not {g.Term}))"));
            selected = choices.Where((_, i) => needed[i] == "unsat").ToList();
            // Never drop a necessary premise from a mixed guard or publish
            // its postconditions alone. Skip null-only trials before checking
            // postconditions and callers, including after minimization.
            if (selected.Count is 0 or > 32 || !includeNullChecks && selected.All(g => g.NullOnly)) return null;
            for (int i = selected.Count - 1; i >= 0; i--)
            {
                string weaker = And(selected.Where((_, j) => j != i).Select(g => g.Term));
                if (AskFacts([$"(and {weaker} (not {defined}))"])[0] == "unsat") selected.RemoveAt(i);
            }
            if (selected.Count is 0 or > 4 || !includeNullChecks && selected.All(g => g.NullOnly)) return null;
        }
        string pre = And(selected.Select(g => g.Term));
        var candidates = posts.DistinctBy(c => c.Text).ToList();
        var checks = AskFacts(new[] { $"(and {pre} {good})", $"(and {pre} (not {defined}))" }
            .Concat(candidates.Select(c => $"(and {pre} {c.Term})")));
        if (checks[0] != "sat" || checks[1] != "unsat") return null;
        var validPosts = candidates.Where((_, i) => checks[i + 2] == "unsat").ToList();

        string suffix = fs ? ")" : ");";
        var lines = new List<string>();
        if (selected.Count > 0)
            lines.Add("Contract.Requires(" + string.Join(" && ", selected.Select(g => g.Text)) + suffix);
        void Ensure(Candidate? c)
        {
            if (c != null) lines.Add("Contract.Ensures(" + c.Text + suffix);
        }
        if (validPosts.FirstOrDefault(c => c.Priority == 0) is { } exactPost) Ensure(exactPost);
        else
        {
            // Prefer a strict bound over its weaker counterpart on the same operand.
            foreach (var relation in validPosts.Where(c => c.Priority == 1).DistinctBy(c => c.OperandName).Take(2))
                Ensure(relation);
            Ensure(validPosts.LastOrDefault(c => c.Priority == 2));
            Ensure(validPosts.FirstOrDefault(c => c.Priority == 3));
            if (validPosts.Any(c => c.Priority == 4))
            {
                string allowed = Or(returns.Select(r => $"(and {r.Path.Smt} (not (= {r.RequireValue().Smt} {Bv(0, 32)})))"));
                if (AskFacts([$"(and {pre} {good} {allowed})"])[0] == "sat")
                    foreach (var condition in validPosts.Where(c => c.Priority == 4)) Ensure(condition);
            }
        }
        return lines.Count == 0 ? null : new(lines.ToArray());
    }
}
