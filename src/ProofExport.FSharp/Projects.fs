namespace ProofExport

open System
open System.Collections.Generic
open System.IO
open System.Text.RegularExpressions
open System.Xml
open System.Xml.Linq

module Projects =
    let private full = Regex(@"(?<![\w.])CONTRACTS_FULL(?![\w.])")
    let private fail (reason: string) = raise (InvalidDataException reason)

    let private attribute name (element: XElement) =
        if isNull element then None
        else element.Attribute(XName.Get name) |> Option.ofObj |> Option.map _.Value

    // Only match literal paths within the snapshot. A file called Prove.fs
    // may be unrelated, and an MSBuild expression is not a literal path.
    let private removedInclude (project: string) (removed: HashSet<string>) item =
        match attribute "Include" item with
        | None -> false
        | Some path when path = "" || path.Contains('$') || path.StartsWith('/') -> false
        | Some path ->
            let step parts segment =
                match parts, segment with
                | None, _ | Some [], ".." -> None
                | Some (_ :: rest), ".." -> Some rest
                | _, ("" | ".") -> parts
                | Some rest, name -> Some (name :: rest)
            let folder = project.Split('/') |> Array.toList |> List.rev |> List.tail
            path.Replace('\\', '/').Split('/')
            |> Array.fold step (Some folder)
            |> Option.exists (List.rev >> String.concat "/" >> removed.Contains)

    // Slice the original text so comments, layout and line endings survive.
    type private Source(text: string) =
        let lines =
            [| yield 0
               for i in 0 .. text.Length - 1 do
                   if text[i] = '\n' then yield i + 1 |]
        let start (item: IXmlLineInfo) = lines[item.LineNumber - 1] + item.LinePosition - 2

        member _.Element(item: XElement) =
            let first = start item
            let suffix = if item.IsEmpty then "/>" else "</" + item.Name.LocalName + ">"
            let last = text.IndexOf(suffix, first, StringComparison.Ordinal)
            if last < 0 then fail "cannot isolate the project element"
            first, last + suffix.Length, None

        member _.Constants(item: XElement) =
            for node in item.Nodes() do
                match node with
                | :? XCData -> fail "complex DefineConstants value"
                | :? XText -> ()
                | _ -> fail "complex DefineConstants value"
            if isNull item.FirstNode then fail "empty DefineConstants value"
            let first = start item.FirstNode + 1
            let last = text.IndexOf('<', first)
            let raw = text.Substring(first, last - first)
            // Decoded offsets cannot safely be used to edit an XML entity.
            if raw.Contains('&') then fail "entity-encoded DefineConstants requires manual review"
            first, last, raw

    let private constants (item: XElement) = item.Name.LocalName = "DefineConstants"

    // A Debug-only definition must not protect a new Release definition.
    let private definition (item: XElement) =
        item.Value, attribute "Condition" item, attribute "Condition" item.Parent

    let private replacement keepInherited (raw: string) =
        let tokens =
            raw.Split(';', ',')
            |> Array.map _.Trim()
            |> Array.filter ((<>) "CONTRACTS_FULL")
        let inherited token = token = "" || token = "$(DefineConstants)"
        if tokens.Length = 0 || (not keepInherited && Array.forall inherited tokens) then None
        else
            let value = Regex.Replace(raw, @"(^|[;,])\s*CONTRACTS_FULL\s*(?=[;,]|$)", "").TrimStart(';', ',')
            if full.IsMatch value then fail "ambiguous CONTRACTS_FULL definition"
            Some value

    let private collapse (baseline: XDocument) (deletes: HashSet<XElement>) =
        let removable (node: XNode) =
            match node with
            | :? XElement as e -> deletes.Contains e
            | :? XText as t -> String.IsNullOrWhiteSpace t.Value
            | _ -> false
        let parents = deletes |> Seq.map _.Parent |> Seq.distinct |> Seq.toArray
        for group in parents do
            if not (isNull group) && (group.Name.LocalName = "ItemGroup" || group.Name.LocalName = "PropertyGroup")
               && Seq.forall removable (group.Nodes())
               && (baseline.Descendants(group.Name) |> Seq.forall _.HasElements) then
                deletes.ExceptWith(group.Elements())
                deletes.Add(group) |> ignore

    let private plan path removed (source: Source) (doc: XDocument) (baseline: XDocument) =
        let existing = baseline.Descendants() |> Seq.filter constants |> Seq.toArray
        let keepInherited = existing |> Array.exists (fun e -> e.Value.Trim() = "$(DefineConstants)")
        let definitions =
            existing |> Array.filter (fun e -> full.IsMatch e.Value) |> Baseline.countBy definition
        let visit (remaining, deletes, changes) (item: XElement) =
            match item.Name.LocalName with
            | "Compile" when removedInclude path removed item ->
                remaining, item :: deletes, changes
            | "DefineConstants" when full.IsMatch item.Value ->
                match Baseline.consume (definition item) remaining with
                | Some rest -> rest, deletes, changes
                | None ->
                    let first, last, raw = source.Constants item
                    match replacement keepInherited raw with
                    | None -> remaining, item :: deletes, changes
                    | value -> remaining, deletes, (first, last, value) :: changes
            | _ -> remaining, deletes, changes
        let remaining, deletes, changes = doc.Descendants() |> Seq.fold visit (definitions, [], [])
        if not remaining.IsEmpty && (not changes.IsEmpty || List.exists constants deletes) then
            fail "cannot distinguish an edited CONTRACTS_FULL definition from a new one"
        let elements = HashSet<XElement>(List.rev deletes)
        collapse baseline elements
        changes @ (elements |> Seq.map source.Element |> Seq.toList)

    let Clean (path: string) (text: string) (original: string) (removed: HashSet<string>) =
        if not (text.Contains("DefineConstants")) && removed.Count = 0 then text
        else
            let doc = XDocument.Parse(text, LoadOptions.SetLineInfo ||| LoadOptions.PreserveWhitespace)
            let baseline = if isNull original then XDocument() else XDocument.Parse original
            let edits = plan path removed (Source text) doc baseline
            let apply (result: string) (first, last, value) =
                match value with
                | None -> SourceEdits.Remove result first last false
                | Some replacement -> result.Remove(first, last - first).Insert(first, replacement)
            let cleaned = edits |> List.sortByDescending (fun (first, _, _) -> first) |> List.fold apply text
            if not edits.IsEmpty then XDocument.Parse cleaned |> ignore
            cleaned
