using System.Text.RegularExpressions;

namespace ProofExport;

static class Sources
{
    // Retained code may still need ContractFailedEventArgs, an attribute
    // spelled [Pure], or a call such as Contract.ForAll.
    static readonly HashSet<string> contractTypes = typeof(System.Diagnostics.Contracts.Contract).Assembly
        .GetExportedTypes().Where(t => t.Namespace == "System.Diagnostics.Contracts")
        .SelectMany(t => t.Name.EndsWith("Attribute", StringComparison.Ordinal)
            ? new[] { t.Name, t.Name[..^9] } : new[] { t.Name }).ToHashSet(StringComparer.Ordinal);

    public static bool ContractType(string identifier) => contractTypes.Contains(identifier);

    public static bool MightContainProof(string text) =>
        text.Contains("Contract") || text.Contains("Prove") || text.Contains("NoAlloc") || text.Contains("NoEscape")
        || text.Contains("NoOverflow") || text.Contains("NoThrow") || text.Contains("MustThrow") || text.Contains("Throws") || text.Contains("EquivalentTo") || text.Contains("Deterministic")
        || text.Contains("DecisionTable") || text.Contains("StateMachine") || text.Contains("Reachable")
        || text.Contains("Impure") || text.Contains("SeparateInputs") || text.Contains("DefaultComparer")
        || text.Contains("Owned") || text.Contains("Borrowed") || text.Contains("CheckOwnership");

    static string Template(string name)
    {
        using var reader = new StreamReader(typeof(Sources).Assembly.GetManifestResourceStream(name) ?? throw new InvalidDataException($"Missing resource {name}"));
        return reader.ReadToEnd().ReplaceLineEndings("\n").Trim();
    }

    // Compare the contents, never discard a file just because it is called Prove.cs.
    static readonly string csHelper = Template("Prove.cs"), fsHelper = Template("Prove.fs");

    public static string? Clean(string text, string? original, bool fsharp)
    {
        if (!MightContainProof(text)) return text;
        if (original == null)
        {
            var normalized = text.ReplaceLineEndings("\n").Trim();
            if (normalized == (fsharp ? fsHelper : csHelper)) return null;
            // Exact copies from older releases, including the 0.1.8 templates.
            if (normalized.StartsWith("// The marks dotnet-prove", StringComparison.Ordinal))
            {
                var hash = Convert.ToHexString(System.Security.Cryptography.SHA256.HashData(System.Text.Encoding.UTF8.GetBytes(normalized)));
                if (fsharp
                    ? hash is "8503888F0F5C3387DE49FA823E2F8EBB9CE6F3274B41EBC230AE3F71039714E8"
                           or "EE4E9BFBCF6B7245D4CD9757D52F14C3FE85F2B6F22EA211AFB359D52FA32D70"
                           or "800A24D5BC8F2BE00F1235F61EA1B08358683F52C3BBF704301E4A45B006FA88"
                           or "ACCC931AE2A609DF3F60B9B942AE686410568B078494EFEBE6C2B3E9DDA168D3"
                           or "3D6C649387D5A7E9DC5E9268AC32E95D673E8E0CFA86969750E579605EB16DAE"
                           or "9220B139A2E558D174C2C65C14253859BBB3EA33DB2C17D976EA3984761664D3"
                           or "6B3754B535887845F7BBB589F3FFFCE9F1E0F8D3E9C7F62DE19B1268E7889131"
                           or "4AA35104678287576D68FABB4CAD150253ED6EAEEBCD95A602C9A281A9B09C83"
                           or "240A4FE1CF18DFA8483F3549969113456BF806FF0E5B4880B7EF9F5D6C25A71B"
                           or "A785C1F31CEDE228C7E18754538419103BB0E0786415B658B8FDC7BE1323833F"
                           or "BE998E95766F825BDEAD3035B72EB42C977921756E36FE21AEF35EBEC437C9D7"
                           or "D0DF7F11770E402EC0DE869FBAF795B929A85BFAD8173840A6EFE62AACC93C69"
                    : hash is "E136C6C1846340D4E5AF7381200DCC65DA7C7E42EB9FD47D030000895E6B293F"
                           or "5271AAC1CC61EF2D6C222CB6F43552134859A8D83B0D3D943D7342F2667610B1"
                           or "D5E9A7D86751D8EFECB12AC8CF15154BF830593CD795C0B288111E3770BE02D5"
                           or "3257C400A87D5A6D1099D0C19C63F400094368D81F36EC455279006E26714C32"
                           or "9E4E362CF76BA21AA05D3955AD6DF94C8ABD02970FF284754C4636FAE00D3B42"
                           or "AD65C0401F29D4C147514D8487BA03B58D2590CF92C1D0B24D58B0E521FA50DE"
                           or "61F2EA38DB4350D6FBB2F026BF58631ECA484B4374EE758377A83E3E24803C2C"
                           or "6B3012EF5F33FE5013C76168718C24481D2A5D53D1B76D983BD5506B92784E3C"
                           or "71B861D5EE260F2C3EED9348F0582339D28B23B350DCF676D495B5CBECFA6DDC"
                           or "EC9CA32A43AD8600C274D51E6D8AF8D52F7667456B2BE6EC72086C7133182635"
                           or "97D65F6521FB28E0AEA6E1FF5E62983A6D1C80DBBE2A05CF1FE294B83198F2CF"
                           or "81E12F6F09174FEADFA72E0AC2371B9FE994EA36F70796EC3371CB52634B3289")
                    return null;
            }
        }

        Part[] Scan(string source) => fsharp ? FSharpSource.Scan(source) : CSharpSource.Scan(source);
        var current = Scan(text);
        var baseline = original == null ? [] : Scan(original);
        var existing = baseline.Where(IsCandidate).ToList();
        var edits = new List<Part>();
        var effects = current.Where(p => p.Kind == "effect").ToArray();
        static bool Spec(Part p) => p.Kind is "spec" or "invariant";
        var specs = current.Where(Spec).ToArray();
        static bool IsCandidate(Part p) => p.Kind is not ("member" or "effect" or "declaration" or "type" or "container" or "conditional");
        static bool Contains(Part outer, Part inner) => outer.Start <= inner.Start && inner.End <= outer.End;
        bool Same(Part p, Part old) => p.Kind == old.Kind && p.Owner == old.Owner
            && text[p.Start..p.End] == original![old.Start..old.End];
        // Syntax alone cannot distinguish a new overload from a signature
        // respelled with an alias (int vs System.Int32, for instance).
        bool SameMember(Part p, Part old) => p.Owner == old.Owner ||
            (!fsharp && p.Owner.Split('(', 2)[0] == old.Owner.Split('(', 2)[0]);
        void Stop(Part p, string reason) =>
            throw new InvalidDataException($"line {1 + text.AsSpan(0, p.Start).Count('\n')}: {reason}. Review this change manually.");

        foreach (var part in current.Where(IsCandidate).OrderBy(p => p.Start).ThenByDescending(p => p.End))
        {
            if (!Spec(part) && specs.Any(s => Contains(s, part))) continue;
            int match = existing.FindIndex(old => Same(part, old));
            if (match >= 0)
            {
                existing.RemoveAt(match);
                continue;
            }
            if (part.Risk.Length > 0) Stop(part, part.Risk);
            if (Spec(part) && baseline.Any(p => p.Kind == "member" && SameMember(part, p)))
                Stop(part, "a proof attribute would remove a pre-existing member");
            if (part.Kind is "proof" or "contract" or "invariant" && effects.Any(e => Contains(part, e)))
                Stop(part, "proof argument may have side effects");
            edits.Add(part);
        }
        if (current.FirstOrDefault(p => p.Kind == "conditional") is { } conditional)
            Stop(conditional, conditional.Risk);
        if (edits.Count == 0) return text;
        foreach (var added in edits)
            if (existing.Any(old => old.Kind == added.Kind && (SameMember(added, old) ||
                    original![old.Start..old.End] == text[added.Start..added.End])))
                Stop(added, "cannot distinguish a modified existing annotation from a new one");

        // A new static class consisting entirely of removed specs is itself
        // proof-only, including when it was added to an existing source file.
        foreach (var container in current.Where(p => p.Kind == "container"))
        {
            if (baseline.Any(p => p.Owner == container.Owner && p.Kind is "type" or "container")) continue;
            var members = current.Where(p => p.Kind == "member" && Contains(container, p));
            if (!members.All(m => edits.Any(e => Spec(e) && Contains(e, m)))) continue;
            edits.RemoveAll(e => Contains(container, e));
            edits.Add(container);
        }
        string Apply(bool keepImports)
        {
            string result = text;
            int next = text.Length;
            foreach (var part in edits.OrderByDescending(p => p.Start))
            {
                if (keepImports && part.Kind == "import") continue;
                if (part.End > next) Stop(part, "overlapping proof edits");
                result = Remove(result, part.Start, part.End, fsharp && part.Kind is "contract" or "proof");
                next = part.Start;
            }
            return result;
        }
        string cleaned = Apply(false);
        if (edits.Any(p => p.Kind == "import") && (fsharp
                ? Regex.Matches(cleaned, @"\b\w+\b").Any(m => ContractType(m.Value))
                : CSharpSource.UsesContracts(cleaned)))
            cleaned = Apply(true);
        var remaining = Scan(cleaned);
        if (original == null && edits.Any(p => Spec(p) || p.Kind is "helper" or "container") &&
            (fsharp ? !remaining.Any(p => p.Kind == "declaration") : CSharpSource.Empty(cleaned)))
            return null;
        return cleaned;
    }

    // Whole-line annotations take their indentation and line terminator with
    // them. For inline annotations leave the surrounding statement intact.
    public static string Remove(string text, int start, int end, bool semicolon = false)
    {
        int line = text.AsSpan(0, start).LastIndexOf('\n') + 1;
        if (semicolon && end < text.Length && text[end] == ';') end++;
        while (end < text.Length && text[end] is ' ' or '\t') end++;
        if (text.AsSpan(line, start - line).IsWhiteSpace() &&
            (end == text.Length || text[end] is '\r' or '\n'))
        {
            start = line;
            if (end < text.Length && text[end] == '\r') end++;
            if (end < text.Length && text[end] == '\n') end++;
            // A blank separator on both sides of a removed declaration
            // belongs to just one side now.
            int previous = start > 0 ? text.AsSpan(0, start - 1).LastIndexOf('\n') + 1 : 0;
            bool blankBefore = text.AsSpan(previous, start - previous).IsWhiteSpace();
            if (blankBefore && end < text.Length && text[end] == '\r') end++;
            if (blankBefore && end < text.Length && text[end] == '\n') end++;
            if (blankBefore && end == text.Length) start = previous;
        }
        return text.Remove(start, end - start);
    }
}
