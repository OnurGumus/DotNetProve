namespace ProofExport

open System
open System.IO

// Each occurrence on the fork protects one exact match in the new snapshot.
module internal Baseline =
    let countBy key items = items |> Array.countBy key |> Map.ofArray

    let consume key remaining =
        match Map.tryFind key remaining with
        | Some 1 -> Some (Map.remove key remaining)
        | Some n -> Some (Map.add key (n - 1) remaining)
        | None -> None

// Use the same half-open spans for both languages. Keep the original text
// outside edits, including indentation, line endings and unrelated comments.
module SourceEdits =
    let private stop (text: string) (part: Part) (reason: string) =
        let line = 1 + text.AsSpan(0, part.Start).Count('\n')
        raise (InvalidDataException($"line {line}: {reason}. Review this change manually."))

    let private afterNewline (text: string) index =
        let i = if index < text.Length && text[index] = '\r' then index + 1 else index
        if i < text.Length && text[i] = '\n' then i + 1 else i

    let Remove (text: string) start finish semicolon =
        let line = text.AsSpan(0, start).LastIndexOf('\n') + 1
        let mutable last = finish
        if semicolon && last < text.Length && text[last] = ';' then last <- last + 1
        while last < text.Length && (text[last] = ' ' || text[last] = '\t') do
            last <- last + 1
        if text.AsSpan(line, start - line).IsWhiteSpace() &&
           (last = text.Length || text[last] = '\r' || text[last] = '\n') then
            // If there were blank separators on both sides of this line,
            // keep just one. At end of file remove the trailing blank too.
            let previous = if line = 0 then 0 else text.AsSpan(0, line - 1).LastIndexOf('\n') + 1
            let blank = text.AsSpan(previous, line - previous).IsWhiteSpace()
            let next = afterNewline text last
            let stopAt = if blank then afterNewline text next else next
            let first = if blank && stopAt = text.Length then previous else line
            text.Remove(first, stopAt - first)
        else
            text.Remove(start, last - start)

    let private (|Spec|_|) (part: Part) =
        part.Kind = "spec" || part.Kind = "invariant"

    let private candidate (part: Part) =
        match part.Kind with
        | "member" | "effect" | "declaration" | "type" | "container" | "conditional" -> false
        | _ -> true

    let private contains (outer: Part) (inner: Part) =
        outer.Start <= inner.Start && inner.End <= outer.End

    // C# syntax alone cannot distinguish an overload from a parameter
    // respelled using an alias, such as int in place of System.Int32.
    let private sameMember fsharp (owner: string) (other: string) =
        owner = other || (not fsharp && owner.Split('(', 2)[0] = other.Split('(', 2)[0])

    let private identity (text: string) (part: Part) =
        part.Kind, part.Owner, text.Substring(part.Start, part.End - part.Start)

    let private additions text original fsharp (current: Part[]) (baseline: Part[]) =
        let specs = current |> Array.filter (function Spec -> true | _ -> false)
        let effects = current |> Array.filter (fun p -> p.Kind = "effect")
        let counts = baseline |> Array.filter candidate |> Baseline.countBy (identity original)
        let visit (remaining, edits) (_, part: Part) =
            match Baseline.consume (identity text part) remaining with
            | Some rest -> rest, edits
            | None ->
                if part.Risk.Length > 0 then stop text part part.Risk
                match part with
                | Spec when baseline |> Array.exists (fun p ->
                    p.Kind = "member" && sameMember fsharp part.Owner p.Owner) ->
                    stop text part "a proof attribute would remove a pre-existing member"
                | _ -> ()
                match part.Kind with
                | "proof" | "contract" | "invariant" when Array.exists (contains part) effects ->
                    stop text part "proof argument may have side effects"
                | _ -> remaining, part :: edits

        let remaining, edits =
            current
            |> Array.filter (function
                | Spec -> true
                | part -> candidate part && not (specs |> Array.exists (fun spec -> contains spec part)))
            // Equal spans must report the first refusal in scanner order.
            |> Array.indexed
            |> Array.sortBy (fun (index, p) -> p.Start, -p.End, index)
            |> Array.fold visit (counts, [])
        match current |> Array.tryFind (fun p -> p.Kind = "conditional") with
        | Some part -> stop text part part.Risk
        | None -> ()
        for part in List.rev edits do
            let kind, owner, source = identity text part
            if remaining |> Map.exists (fun (k, o, s) _ -> k = kind && (sameMember fsharp owner o || s = source)) then
                stop text part "cannot distinguish a modified existing annotation from a new one"
        edits

    // A new static class can disappear only when every member disappears
    // with a spec. Never collapse a container already present on the fork.
    let private collapse (current: Part[]) (baseline: Part[]) edits =
        let includeContainer edits (container: Part) =
            let existed =
                baseline |> Array.exists (fun p ->
                    p.Owner = container.Owner && (p.Kind = "type" || p.Kind = "container"))
            let removed (memberPart: Part) =
                edits |> List.exists (function Spec as spec -> contains spec memberPart | _ -> false)
            if existed || current |> Array.exists (fun p ->
                p.Kind = "member" && contains container p && not (removed p)) then edits
            else container :: List.filter (contains container >> not) edits
        current |> Array.filter (fun p -> p.Kind = "container") |> Array.fold includeContainer edits

    type Plan(text: string, original: string, fsharp: bool, current: Part[], baseline: Part[]) =
        let edits =
            match additions text original fsharp current baseline with
            | [] -> []
            | added -> collapse current baseline added |> List.rev |> List.sortByDescending _.Start

        member _.IsEmpty = List.isEmpty edits
        member _.HasImports = edits |> List.exists (fun p -> p.Kind = "import")
        member _.RemovesDeclarations =
            edits |> List.exists (function Spec -> true | p -> p.Kind = "helper" || p.Kind = "container")

        member _.Apply(keepImports: bool) =
            let apply (result: string, next) (part: Part) =
                if keepImports && part.Kind = "import" then result, next
                // Removing a whole line can also consume a blank separator.
                elif part.End > next || part.End > result.Length then
                    stop text part "overlapping proof edits"
                else
                    let semicolon = fsharp && (part.Kind = "contract" || part.Kind = "proof")
                    Remove result part.Start part.End semicolon, part.Start
            List.fold apply (text, text.Length) edits |> fst
