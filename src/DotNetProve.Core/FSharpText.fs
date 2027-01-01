namespace DotNetProve.Core

open System
open System.Collections.Generic
open System.Reflection.Metadata
open System.Text.RegularExpressions

// Unknown includes both missing source and ambiguous evidence.
type ClauseOrigin =
    | Written = 0
    | Inlined = 1
    | Unknown = 2

// A wrapper can stand for the member when no other method shares its name.
type ClauseNames =
    { Member: string
      Types: string array
      Wrappers: struct (string * bool) array }

module FSharpText =
    let private name c = Char.IsLetterOrDigit c || c = '_' || c = '\''

    // A quote can also end a name (x') or start a type variable ('a).
    let private (|Character|_|) (text: string) at =
        if at + 2 >= text.Length || (at > 0 && name text[at - 1]) then None
        elif text[at + 1] = '\\' then
            let last = text.IndexOf('\'', at + 3)
            if last > 0 && last - at <= 12 then Some(last + 1) else None
        elif text[at + 2] = '\'' then Some(at + 3)
        else None

    type private Mode =
        | Code
        | LineComment
        | BlockComment of depth: int
        | StringLiteral
        | Verbatim
        | Triple

    // Blank comments and literals in a private copy. Keep every line and
    // column aligned with the compiler's one-based sequence points.
    let Lines (text: string) =
        let kept = text.ToCharArray()
        let (|At|_|) (token: string) at =
            String.CompareOrdinal(text, at, token, 0, token.Length) = 0

        let blank i count =
            let stop = min (i + count) text.Length
            for j = i to stop - 1 do
                if text[j] <> '\r' && text[j] <> '\n' then kept[j] <- ' '
            stop

        let rec scan mode i =
            if i < text.Length then
                match mode, text[i], i with
                | Code, '/', At "//" -> scan LineComment (blank i 2)
                | Code, '(', At "(*)" -> scan Code (i + 3) // multiplication
                | Code, '(', At "(*" -> scan (BlockComment 1) (blank i 2)
                | Code, '"', At "\"\"\"" -> scan Triple (blank i 3)
                | Code, '@', At "@\"" -> scan Verbatim (blank i 2)
                | Code, '$', At "$@\""
                | Code, '@', At "@$\"" -> scan Verbatim (blank i 3)
                | Code, '"', _ -> scan StringLiteral (blank i 1)
                | Code, '\'', Character text stop -> scan Code (blank i (stop - i))
                | Code, _, _ -> scan Code (i + 1)
                | LineComment, ('\r' | '\n'), _ -> scan Code (i + 1)
                | BlockComment depth, '(', At "(*" -> scan (BlockComment(depth + 1)) (blank i 2)
                | BlockComment 1, '*', At "*)" -> scan Code (blank i 2)
                | BlockComment depth, '*', At "*)" -> scan (BlockComment(depth - 1)) (blank i 2)
                | StringLiteral, '\\', _
                | Verbatim, '"', At "\"\"" -> scan mode (blank i 2)
                | Triple, '"', At "\"\"\"" -> scan Code (blank i 3)
                | (StringLiteral | Verbatim), '"', _ -> scan Code (blank i 1)
                | _ -> scan mode (blank i 1)
        scan Code 0
        String(kept).ReplaceLineEndings("\n").Split('\n')

    [<Struct>]
    type private Range =
        { Line: int
          Column: int
          EndLine: int
          EndColumn: int }

    let private range (p: SequencePoint) =
        { Line = p.StartLine; Column = p.StartColumn; EndLine = p.EndLine; EndColumn = p.EndColumn }

    let private occurrences (lines: string array) span (word: string) = seq {
        for line = span.Line to min span.EndLine lines.Length do
            let text = lines[line - 1]
            let finish = if line = span.EndLine then min (span.EndColumn - 1) text.Length else text.Length
            let mutable start = if line = span.Line then span.Column - 1 else 0
            while start <= finish - word.Length do
                let at = text.IndexOf(word, start, finish - start, StringComparison.Ordinal)
                if at < 0 then start <- finish + 1
                else
                    start <- at + word.Length
                    if (at = 0 || not (name text[at - 1])) && (start = text.Length || not (name text[start])) then
                        yield struct (line, at + 1)
    }

    let private containsAny lines span words =
        words |> List.exists (fun word -> occurrences lines span word |> Seq.isEmpty |> not)

    let Throws lines point =
        containsAny lines (range point)
            [ "raise"; "failwith"; "failwithf"; "invalidArg"; "invalidOp"; "nullArg"; "reraise"; "rethrow" ]

    // An abbreviation, extension, parameter or local value can reuse a name.
    // A binding ends at its = and an attribute ([<Prove>]) starts the next one.
    let private rebound (lines: string array) id =
        Regex.IsMatch(String.Join('\n', lines),
            @"\b(type|module|and|let|use|as|fun|for)\b[^=.\[]*(?<![\w.])" + id + @"\b(?!\s*\.)")

    let private onlyCalled (lines: string array) (id: string) =
        let file = { Line = 1; Column = 1; EndLine = lines.Length; EndColumn = lines[lines.Length - 1].Length + 1 }
        not (rebound lines id) &&
            (occurrences lines file id |> Seq.forall (fun struct (line, column) ->
                lines[line - 1].Substring(column - 1 + id.Length).TrimStart().StartsWith('(')))

    let private qualifier (text: string) at =
        if at = 0 || text[at - 1] <> '.' then ""
        else
            let rec first i =
                if i > 0 && (name text[i - 1] || text[i - 1] = '.') then first (i - 1) else i
            let start = first (at - 1)
            let id = text.Substring(start, at - 1 - start)
            if id.StartsWith("global.", StringComparison.Ordinal) then id.Substring(7) else id

    // A function body compiles to a method of its own. Even a fully
    // qualified name inside one is insufficient evidence for its enclosing call.
    let private uses lines span names = seq {
        let outsideFunction line column =
            not (containsAny lines { span with EndLine = line; EndColumn = column } [ "fun"; "function"; "lazy" ])
        for struct (line, column) in occurrences lines span names.Member do
            let owner = qualifier lines[line - 1] (column - 1)
            let certain =
                owner.Length > 0 &&
                Array.exists (fun t -> t = owner || t.EndsWith("." + owner, StringComparison.Ordinal)) names.Types &&
                not (rebound lines (owner.Substring(owner.LastIndexOf('.') + 1))) &&
                outsideFunction line column
            yield struct (line, column, certain)
        for struct (id, unique) in names.Wrappers do
            for struct (line, column) in occurrences lines span id do
                let certain =
                    unique && (column = 1 || lines[line - 1][column - 2] <> '.') &&
                    onlyCalled lines id && outsideFunction line column
                yield struct (line, column, certain)
    }

    let private contains outer inner =
        (outer.Line, outer.Column) <= (inner.Line, inner.Column) &&
        (outer.EndLine, outer.EndColumn) >= (inner.EndLine, inner.EndColumn)

    // The argument may have a narrower sequence point than the statement.
    // Start there and walk back to the first enclosing range naming the clause.
    let private claims (source: Func<DocumentHandle, string array>) names (points: SequencePoint array) call =
        let before = points |> Seq.skipWhile (fun p -> p.Offset > call)
        match Seq.tryHead before with
        | None -> None
        | Some at ->
            match source.Invoke at.Document with
            | null -> None
            | lines ->
                before
                |> Seq.filter (fun p -> p.Document = at.Document && contains (range p) (range at))
                |> Seq.map (fun p -> uses lines (range p) names |> Set.ofSeq)
                |> Seq.tryFind (Set.isEmpty >> not)
                |> Option.defaultValue Set.empty
                |> Some

    // A copy inside a written clause can share its range. When there are
    // more calls than distinct candidates, require both preconditions but
    // keep both postconditions. Dropping an Ensures would hide an obligation.
    let private classify names all found =
        if Set.isEmpty found then ClauseOrigin.Inlined
        else
            let rivals = all |> List.filter (fun other -> not (Set.isEmpty (Set.intersect found other)))
            if rivals.Length > (Set.unionMany rivals).Count then
                if names.Member = "Ensures" then ClauseOrigin.Unknown else ClauseOrigin.Inlined
            elif Set.forall (fun struct (_, _, certain) -> certain) found then ClauseOrigin.Written
            else ClauseOrigin.Unknown

    let Origins (points: seq<SequencePoint>) source (calls: int array) names =
        let newestFirst =
            points |> Seq.filter (fun p -> not p.IsHidden) |> Seq.sortBy (fun p -> p.Offset) |> Seq.toArray |> Array.rev
        let evidence = calls |> Array.map (claims source names newestFirst)
        let known = evidence |> Array.choose id |> Array.toList
        // Missing evidence for even one call can affect every other claim.
        let results = Dictionary<int, ClauseOrigin>()
        if known.Length <> calls.Length then
            for call in calls do results.Add(call, ClauseOrigin.Unknown)
        else
            known |> List.iteri (fun i found -> results.Add(calls[i], classify names known found))
        results
