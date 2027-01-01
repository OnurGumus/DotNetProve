using System.Reflection;
using System.Reflection.Metadata;
using System.Text.Json;

// Each trial is a fresh proof. A speculative attribute must never be visible
// to another method as a promise made by its callee.
enum Trial { None, Contracts, Pure, NoAlloc, NoEscape, NoThrow, Throws }

sealed partial class Proof
{
    // Restrict speculative trials only. Keep the caller graph and regular
    // proof run intact, including checks outside the editor selection.
    sealed record DiscoveryScope(string[] Files, int First, int Last);

    public (int Examined, bool FoundName) Discover(Module m, Options options, bool editor, string? zeroDir,
        Func<MethodDefinitionHandle, int, Solver, Trial, ProofResult> check, DiscoveryReport? report = null)
    {
        var callers = new Dictionary<string, HashSet<MethodDefinitionHandle>>();
        var candidates = new List<(MethodRef Method, bool Scope, int Calls, int Size)>();
        var selection = editor && Environment.GetEnvironmentVariable("DOTNETPROVE_DISCOVERY_SCOPE") is { Length: > 0 } json
            ? JsonSerializer.Deserialize<DiscoveryScope>(json) : null;
        bool foundName = false;
        foreach (var h in m.R.MethodDefinitions)
        {
            var md = m.R.GetMethodDefinition(h);
            if (md.RelativeVirtualAddress == 0) continue;
            var method = world.Resolve(m, h).RequireDefinition();
            if (world.Templates.Contains(method)) continue;
            bool scope = false;
            var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
            int calls = 0;
            // Include callers outside --only, even those we won't suggest edits for.
            foreach (var (target, _) in Calls(m, body))
            {
                calls++;
                if (target?.Key is not string key) continue;
                if (!callers.TryGetValue(key, out var sites)) callers[key] = sites = [];
                sites.Add(h);
                scope |= key == OpenScopeCall
                    || key == OpenTemporary && ZeroLoanMember(target, "BflatLib")
                    || key == TemporaryRun && ZeroLoanMember(target, "FSharp.Control");
            }
            string name = m.R.GetString(md.Name);
            if (!string.IsNullOrEmpty(options.Only) && options.Only != name) continue;
            // An excluded method helps diagnose the filter but cannot
            // count as examined. Annotated methods are checked separately.
            foundName = true;
            if (world.Implementations.ContainsKey(method)) continue;
            // The editor includes both original and remapped preview paths.
            if (selection != null && (m.SourceAt(h, 0) is not { } point ||
                point.Line < selection.First || point.Line > selection.Last ||
                !selection.Files.Contains(point.File, OperatingSystem.IsWindows()
                    ? StringComparer.OrdinalIgnoreCase : StringComparer.Ordinal))) continue;
            // F# can put a lambda's source location on Invoke rather than
            // on its generated type. Keep its calls above, but suggest
            // attributes only on methods the user can edit.
            var owner = m.R.GetTypeDefinition(md.GetDeclaringType());
            if (m.IsFSharp && name == "Invoke" && owner.Attributes.HasFlag(TypeAttributes.SpecialName)
                && m.R.GetString(owner.Name).Contains('@')) continue;
            if (md.Attributes.HasFlag(MethodAttributes.SpecialName) || md.GetGenericParameters().Count != 0
                || owner.GetGenericParameters().Count != 0
                || name.IndexOfAny(['<', '@']) >= 0 || m.TypeName(md.GetDeclaringType()) == "Prove"
                || m.HasAttribute(h, "CompilerGeneratedAttribute") || m.HasAttribute(h, "ProveAttribute")
                || m.HasAttribute(h, "DecisionTableAttribute") || m.HasAttribute(h, "AggregateAttribute") || m.HasAttribute(h, "StateMachineAttribute") || m.HasAttribute(h, "ReachableAttribute")
                || m.HasAttribute(h, "ConcurrentProveAttribute") || m.HasAttribute(h, "MustThrowAttribute") || m.HasAttribute(h, "ThrowsAttribute")
                || m.HasAttribute(h, "ProveFailsAttribute") || m.HasAttribute(h, "EquivalentToAttribute")
                // A guarantee of the placeholder would be trusted for its target.
                || m.HasAttribute(h, "AssumeContractAttribute")
                || m.HasAttribute(h, "DeterministicAttribute") || m.HasAttribute(h, "NoEscapeAttribute") || m.HasOwnership(h)
                || m.HasAttribute(h, "IteratorStateMachineAttribute") || m.HasAttribute(h, "AsyncStateMachineAttribute"))
                continue;
            if (!string.IsNullOrEmpty(zeroDir) && Path.EndsInDirectorySeparator(zeroDir)
                && m.SourceAt(h, 0) is { } src && src.File.StartsWith(zeroDir,
                    OperatingSystem.IsWindows() ? StringComparison.OrdinalIgnoreCase : StringComparison.Ordinal)) continue;
            candidates.Add((method, scope, calls, body.Length));
        }

        int offered = 0, notes = 0;
        using var solver = new Solver(options);
        var safe = new HashSet<(MethodDefinitionHandle, int)>();
        // Reuse completed caller checks across guards. Never reuse timeouts.
        string? callerFailure = null;
        string? callerCondition = null;
        static string Condition(ProofResult r) => r.Opaque.Count != 0
            ? "depends on [OpaqueDeterministic] " + string.Join(", ", r.Opaque.Order())
            : r.Trusted.Count != 0 ? "depends on [AssumeContract] " + string.Join(", ", r.Trusted.Select(t => t.Key).Order())
            : "depends on an unverified assumption: " + TrustedAssume.Describe(r.Unverified);
        bool Proved(ProofResult r) => !r.Conditional &&
            SuggestionRules.Verified(r.Result, r.Relies.Count, r.Boundaries.Count, r.Diagnostics.Count);
        bool SafeCaller(MethodDefinitionHandle h, int width)
        {
            if (!safe.Contains((h, width)))
            {
                var caller = world.Resolve(m, h).RequireDefinition();
                // Without a contract the callee is inlined. Require a complete
                // proof of the caller, including every use of the original body.
                if (m.HasOwnership(h) || SuggestionRules.ExcludedCaller(m.HasAttribute(h, "ProveFailsAttribute"), m.HasAttribute(h, "NoEscapeAttribute"),
                        caller.Key.Contains("::.cctor("))) return false;
                var result = check(h, width, solver, Trial.None);
                if (result.Conditional) callerCondition = Condition(result);
                if (result.Refuted) callerFailure = $"Caller {caller.Key} (nint {width}): {result.Result.Split('\n')[0]}";
                if (!Proved(result)) return false;
                safe.Add((h, width));
            }
            return true;
        }
        // Start with leaf methods, so a costly caller cannot delay all of its helpers.
        foreach (var (method, scope, _, _) in candidates.OrderBy(c => c.Calls).ThenBy(c => c.Size))
        {
            var h = method.H;
            var md = m.R.GetMethodDefinition(h);
            string name = m.R.GetString(md.Name);
            var source = m.SourceAt(h, 0);
            var lines = new List<string>();
            bool Has(string attr) => m.HasAttribute(h, attr + "Attribute");
            var reasons = new List<(string Trial, string Reason)>();
            ProofResult Attempt(int width, Trial trial)
            {
                var result = check(h, width, solver, trial);
                if (!Proved(result))
                {
                    string reason = result.Result != "proved" ? result.Result.Split('\n')[0].Split(" when ")[0]
                        : result.Conditional ? Condition(result)
                        : result.Boundaries.Count != 0 ? "depends on object checks in " + string.Join(", ", result.Boundaries.Select(b => Short(b.Key)).Order())
                        : result.Relies.Count != 0 ? "depends on contracts in " + string.Join(", ", result.Relies.Select(b => Short(b.Key)).Order())
                        : "has outstanding diagnostics";
                    reasons.Add(($"{trial} (nint {width})", reason));
                }
                return result;
            }
            void Attribute(Trial trial)
            {
                if (options.Widths.All(w => Proved(Attempt(w, trial))))
                    lines.Add(m.IsFSharp ? $"[<{trial}>]" : $"[{trial}]");
            }
            void Exceptions()
            {
                // Execute guards as part of the body before considering NoThrow,
                // which treats recognized entry guards as preconditions.
                var types = new SortedSet<string>(StringComparer.Ordinal);
                foreach (int width in options.Widths)
                {
                    var result = Attempt(width, Trial.Throws);
                    if (!Proved(result))
                    {
                        Attribute(Trial.NoThrow);
                        return;
                    }
                    types.UnionWith(result.Thrown!);
                }
                if (types.Count == 0)
                {
                    Attribute(Trial.NoThrow);
                    return;
                }
                // One atomic edit. A subset of the list need not be valid.
                lines.Add(m.IsFSharp
                    ? "[<" + string.Join("; ", types.Select(t => $"Throws(typeof<global.{t}>)")) + ">]"
                    : "[" + string.Join(", ", types.Select(t => $"Throws(typeof(global::{t}))")) + "]");
            }
            int known = callers.GetValueOrDefault(method.Key)?.Count ?? 0;
            string? blocked = null;
            callerFailure = null;
            callerCondition = null;
            var advice = new List<Advice>();
            bool incomplete = false;
            int verifiedWidths = 0;
            string? witness = null;
            using var budget = new CancellationTokenSource(options.SuggestBudget);
            solver.Budget = budget.Token;
            try
            {
                if (scope) Attribute(Trial.NoEscape);
                else
                {
                    if (!m.RequiresPurity(h) && !Has("Impure")) Attribute(Trial.Pure);
                    if (!Has("NoAlloc")) Attribute(Trial.NoAlloc);
                    if (!Has("NoThrow")) Exceptions();
                    advice.AddRange(DiscoverWorkflow(method, solver, options));
                    if (CanInfer(m, h, discovery: true))
                    {
                        string[]? common = null;
                        bool agrees = true, dependsOnContract = false;
                        foreach (int width in options.Widths)
                        {
                            var r = Attempt(width, Trial.Contracts);
                            incomplete |= r.Result.Contains("calls nest too deep") || r.Result.Contains("a loop still runs")
                                || r.HasUnknown;
                            if (r.Refuted) witness = $"Unguarded execution (nint {width}): {r.Result.Split('\n')[0]}";
                            if (Proved(r)) verifiedWidths++;
                            dependsOnContract |= r.Relies.Count != 0;
                            // A disagreement rules out a common edit. Keep checking the
                            // remaining widths for body failures and counterexamples.
                            if (!agrees) continue;
                            if (!SuggestionRules.SameSuggestion(r.Suggested != null && !r.Conditional, r.Boundaries.Count, r.Diagnostics.Count,
                                    common != null && r.Suggested != null && !common.SequenceEqual(r.Suggested.Lines)))
                            {
                                common = null;
                                agrees = false;
                                continue;
                            }
                            common = r.Suggested!.Lines;
                        }
                        if (common?.Any(s => s.StartsWith("Contract.Requires(")) == true)
                        {
                            // Never strengthen a contract based on an existing
                            // promise, a delegate call or an unresolved dispatch.
                            // A sealed override or final interface implementation
                            // can still be called through a different metadata slot.
                            bool dispatch = md.Attributes.HasFlag(MethodAttributes.Virtual)
                                || m.R.GetTypeDefinition(md.GetDeclaringType()).GetMethodImplementations()
                                    .Any(i => m.R.GetMethodImplementation(i).MethodBody == h);
                            if (SuggestionRules.WithholdGuard(Contracts(method).Has, dispatch, world.FunctionTargetsOf(m).Contains(h),
                                    known, known > 0 && (Has("NoOverflow") || Has("NoThrow") || Has("NoAlloc") || m.RequiresPurity(h))))
                                blocked = "existing obligations or indirect dispatch";
                            else if (callers.TryGetValue(method.Key, out var sites))
                                foreach (var site in sites)
                                    if (!options.Widths.All(w => SafeCaller(site, w)))
                                    {
                                        blocked = "unverified caller " + world.Resolve(m, site).Key;
                                        if (callerCondition != null) blocked += " " + callerCondition;
                                        break;
                                    }
                        }
                        if (common != null && blocked == null)
                        {
                            // A callee's contract is a hypothesis until its own proof
                            // succeeds. Expose the projected guard only for review.
                            if (!dependsOnContract) lines.AddRange(common);
                            else if (common.FirstOrDefault() is string guardText && guardText.StartsWith("Contract.Requires("))
                                advice.Add(new("Suggested", guardText));
                        }
                    }
                }
            }
            catch (OperationCanceledException) when (budget.IsCancellationRequested)
            {
                incomplete = true;
                advice.Add(new("Incomplete", $"Discovery stopped after the {options.SuggestBudget} ms method budget. Remaining checks are unknown."));
            }
            finally { solver.Budget = default; }
            if (callerFailure != null) advice.Add(new("Refuted", callerFailure));
            if (SuggestionRules.NeedsHints(scope, verifiedWidths, options.Widths.Length, callerFailure != null, blocked != null,
                    lines.Any(s => s.StartsWith("Contract."))))
            {
                try
                {
                    if (!Contracts(method).Has)
                    {
                        var hints = SafetyHints(method, incomplete, options.SuggestNullChecks);
                        if (witness != null)
                        {
                            if (!hints.Concat(advice).Any(a => a.Text.StartsWith("Contract.Requires(")))
                                hints.RemoveAll(a => a.Text.StartsWith("Contract.Ensures("));
                            if (hints.Count > 0 || advice.Any(a => a.Level == "Suggested"))
                                advice.Add(new("Refuted", witness));
                        }
                        foreach (var hint in hints)
                            if (!advice.Contains(hint)) advice.Add(hint);
                    }
                }
                catch (Unsupported) { /* No pattern match on unsupported IL. */ }
            }
            if ((report != null || options.Only != null) && !SuggestionRules.ReportMethod(blocked != null, lines.Count, advice.Count))
            {
                string detail = reasons.Count > 0 ? string.Join(". ", reasons.GroupBy(r => r.Reason)
                    .Select(group => $"{string.Join(", ", group.Select(r => r.Trial).Distinct())} — {group.Key}"))
                    : "No supported inference pattern produced a candidate for this signature and body.";
                advice.Add(new("No suggestion", detail.TrimEnd('.') + ". Try an explicit Boolean spec for the intended rule."));
            }
            object Entry() => new
            {
                assembly = m.Name, method = method.Key, name, file = source?.File, line = source?.Line,
                suggestions = lines, callers = known, withheld = blocked,
                advice = advice.Select(a => new { level = a.Level, text = a.Text,
                    spec = editor || options.SuggestSpecs ? a.Spec : null })
            };
            if (report != null)
            {
                if (SuggestionRules.ReportMethod(blocked != null, lines.Count, advice.Count)) report.methods.Add(Entry());
                continue;
            }
            if (blocked != null)
                Console.WriteLine($"Withheld precondition for {method.Key} ({blocked})");
            if (lines.Count == 0 && advice.Count == 0) continue;
            bool change = SuggestionRules.Change(lines.Count, advice.Any(a => a.Level == "Suggested"));
            if (change) offered++; else notes++;
            bool guard = lines.Any(s => s.StartsWith("Contract.Requires("));
            string location = source is { } at ? $"{at.File}({at.Line}) " : "";
            string title = change ? "Suggestions" : "Review";
            Console.WriteLine($"{location}{title} for {method.Key} (nint {string.Join(",", options.Widths)})");
            foreach (string line in lines)
            {
                string evidence = line.StartsWith("Contract.Requires(") ? "Safety condition"
                    : guard && line.StartsWith("Contract.Ensures(") ? "Proved under that condition" : "Proved";
                Console.WriteLine($"  {evidence}  {line}");
            }
            if (guard)
                Console.WriteLine($"  Review the input domain. Checked {known} direct caller(s) in this assembly. External callers are unknown.");
            foreach (var item in advice)
                Console.WriteLine($"  {item.Level}  {item.Text}");
            if (options.SuggestSpecs && advice.Any(a => a.Spec != null))
            {
                Console.WriteLine("  Review these specs in the same type or module and recheck them after compiling.");
                foreach (var item in advice.Where(a => a.Spec != null))
                    Console.WriteLine(item.Spec);
            }
            if (advice.Any(a => a.Level == "Suggested"))
                Console.WriteLine("  Unverified hints may exclude valid inputs or overstate results. Review branches and callers before using them.");
            if (editor)
                Console.WriteLine("PROVE_SUGGEST " + JsonSerializer.Serialize(Entry()));
        }
        if (report != null) report.examined = candidates.Count;
        else
        {
            Console.WriteLine($"Contract discovery examined {candidates.Count} method(s) and suggested changes for {offered}.");
            if (notes > 0) Console.WriteLine($"Additional review notes for {notes} method(s).");
        }
        return (candidates.Count, foundName);
    }
}
