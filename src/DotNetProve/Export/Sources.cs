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
        text.Contains("Contract") || text.Contains("StatefulModel") || text.Contains("Prove") || text.Contains("NoAlloc") || text.Contains("NoEscape")
        || text.Contains("NoOverflow") || text.Contains("NoThrow") || text.Contains("MustThrow") || text.Contains("Throws") || text.Contains("EquivalentTo") || text.Contains("Deterministic")
        || text.Contains("DecisionTable") || text.Contains("Aggregate") || text.Contains("StateMachine") || text.Contains("Reachable")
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
                    ? hash is "CAC61A6520DE71FADD6DDF9C9D5950C8F070DAC403F749121225C522ADE6C75C"
                           or "4F6462962EADE3D1F42A4E130CB7AD00D4B5B36AB69D49D0FAA44B859984BE4B"
                           or "822D08AD9D46751EE2DF4BC6D3F06827DA90F34B713168AFC9D989B19971E44C"
                           or "23915F448E3B7CD5D559B0D21BCB2FCB622024BF004646B50CDED63411CB8012"
                           or "FAB78C5140EA007FF0A10E85D0F4D16D13BA965C5A4660F7F610F8F938683CC7"
                           or "9875237DF3529ECEEF88BC0F954C91BCF8E879F76A2B8458A09B480C8722AEA7"
                           or "F6AAD57AE13ADF17C0304D9B0E4652131E744EEE1365F0CD8FF61F00D518BC4F"
                           or "006E4C10CC89D9CA58B55B598E1DC5DD2117AF604B15BA591386A21214CF477A"
                           or "8503888F0F5C3387DE49FA823E2F8EBB9CE6F3274B41EBC230AE3F71039714E8"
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
                    : hash is "2CE052A2E89E7A0221C4AE26213576F3403FDE8F3A216B93B8E1DE6DDE55C6EA"
                           or "FFC83EBB082729F1760712AC3CF693610D88166673E483B3B0058860FEA31F07"
                           or "8467897BC10611A109E8AE0EFF57C2374C43F2E1B054CC644CC033A3195F47C3"
                           or "7ED5459C8734143A6C5D35BC583A7A3E609C621B4C11B5665EA656C4B8D77A69"
                           or "F6587C4EDBBD2EB215AF4DD9E4FE0A33BCFB7E6D3534A0E6F481E164465557FA"
                           or "2AA0EA2D1362E6778CEC53DA3C1E275413E7AB099836F6310E4BDE2CC5EEB7A9"
                           or "7AF1A57CFB5A1B9A2DF1CF5216957B043DE757AB11BE724CA4204A8F2835807C"
                           or "5E3A14D8E9F8B7A33EE7AD952D97A024F38A6DD8C13D8946AD7BBBAA84E3ED15"
                           or "E136C6C1846340D4E5AF7381200DCC65DA7C7E42EB9FD47D030000895E6B293F"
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
        var plan = new SourceEdits.Plan(text, original ?? "", fsharp, current, baseline);
        if (plan.IsEmpty) return text;
        string cleaned = plan.Apply(keepImports: false);
        if (plan.HasImports && (fsharp
                ? Regex.Matches(cleaned, @"\b\w+\b").Any(m => ContractType(m.Value))
                : CSharpSource.UsesContracts(cleaned)))
            cleaned = plan.Apply(keepImports: true);
        var remaining = Scan(cleaned);
        if (original == null && plan.RemovesDeclarations &&
            (fsharp ? !remaining.Any(p => p.Kind == "declaration") : CSharpSource.Empty(cleaned)))
            return null;
        return cleaned;
    }
}
