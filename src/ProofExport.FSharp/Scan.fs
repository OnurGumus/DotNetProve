namespace ProofExport

open System
open System.Collections.Generic
open System.IO
open System.Text.RegularExpressions
open FSharp.Compiler.CodeAnalysis
open FSharp.Compiler.Syntax
open FSharp.Compiler.Text

// Both parsers report half-open source spans. The exporter compares them with
// the fork before deciding what to remove. Never print an AST back to source.
type Part(start: int, finish: int, kind: string, owner: string, risk: string) =
    member _.Start = start
    member _.End = finish
    member _.Kind = kind
    member _.Owner = owner
    member _.Risk = risk

module FSharpSource =
    let private checker = lazy (FSharpChecker.Create())

    let private name (id: SynLongIdent) =
        id.LongIdent |> List.map _.idText |> String.concat "."

    let private bindingName (SynBinding(headPat = pat)) =
        match pat with
        | SynPat.LongIdent(longDotId = id) -> (List.last id.LongIdent).idText
        | SynPat.Named(ident = SynIdent(id, _)) -> id.idText
        | _ -> ""

    let rec private functionName = function
        | SynExpr.Ident id -> id.idText
        | SynExpr.LongIdent(longDotId = id) -> name id
        | SynExpr.TypeApp(expr = fn) -> functionName fn
        | _ -> ""

    let private knownFunction (fn: string) =
        match fn with
        | "op_Equality" | "op_Inequality" | "op_LessThan" | "op_GreaterThan"
        | "op_LessThanOrEqual" | "op_GreaterThanOrEqual" | "op_BooleanAnd" | "op_BooleanOr"
        | "op_Addition" | "op_Subtraction" | "op_Multiply" | "op_Division" | "op_Modulus" | "op_UnaryNegation"
        | "int" | "int64" | "uint" | "uint64" | "byte" | "float" | "not" | "isNull" | "box"
        | "Contract.Result" | "Contract.OldValue" | "Contract.ForAll" | "Contract.Exists" -> true
        | _ -> false

    let rec private onlyInvariants = function
        | SynExpr.Sequential(expr1 = a; expr2 = b) -> onlyInvariants a && onlyInvariants b
        | SynExpr.App(funcExpr = fn) -> functionName fn = "Contract.Invariant"
        | _ -> false

    let Scan (text: string) =
        let file = "Source.fs"
        let source = SourceText.ofString text
        let options = { FSharpParsingOptions.Default with SourceFiles = [|file|]; ApplyLineDirectives = false }
        let parsed = checker.Value.ParseFile(file, source, options) |> Async.RunSynchronously
        if parsed.ParseHadErrors then
            raise (InvalidDataException($"cannot parse F# source: {parsed.Diagnostics[0].Message}"))
        let starts = ResizeArray([0])
        text |> String.iteri (fun i c -> if c = '\n' then starts.Add(i + 1))
        let offset (p: pos) = starts[p.Line - 1] + p.Column
        let parts = ResizeArray<Part>()
        let add (r: range) kind owner risk =
            parts.Add(Part(offset r.Start, offset r.End, kind, owner, risk))
        // FCS returns the active arm only. An apparently empty module may
        // contain real application code under a different set of defines.
        match parsed.ParseTree with
        | ParsedInput.ImplFile input when not input.Trivia.ConditionalDirectives.IsEmpty ->
            parts.Add(Part(0, text.Length, "conditional", "", "conditional F# source"))
        | _ -> ()
        // Declarations can follow their uses. Collect possible shadowing
        // names before deciding if a short call can be removed.
        let shadowed = HashSet<string>(StringComparer.Ordinal)
        let mutable imported = false
        let declare (id: Ident) =
            if id.idText = "Contract" || id.idText = "Prove" then
                shadowed.Add(id.idText) |> ignore
        ParsedInput.fold (fun () _ node ->
            match node with
            | SyntaxNode.SynModule (SynModuleDecl.Open(SynOpenDeclTarget.ModuleOrNamespace(id, _), _))
                when name id = "System.Diagnostics.Contracts" -> imported <- true
            | SyntaxNode.SynModuleOrNamespace (SynModuleOrNamespace(longId = ids))
            | SyntaxNode.SynModule (SynModuleDecl.NestedModule(moduleInfo = SynComponentInfo(longId = ids)))
            | SyntaxNode.SynTypeDefn (SynTypeDefn(typeInfo = SynComponentInfo(longId = ids))) ->
                List.iter declare ids
            | SyntaxNode.SynModule (SynModuleDecl.ModuleAbbrev(id, _, _))
            | SyntaxNode.SynPat (SynPat.Named(ident = SynIdent(id, _))) -> declare id
            | SyntaxNode.SynPat (SynPat.LongIdent(longDotId = id)) -> List.iter declare id.LongIdent
            | _ -> ()) () parsed.ParseTree

        let attributes (lists: SynAttributes) owner =
            for list in lists do
                let marks =
                    list.Attributes |> List.filter (fun a ->
                        match name a.TypeName with
                        | "NoAlloc" | "SeparateInputs" | "DefaultComparer"
                        | "NoAllocAttribute" | "SeparateInputsAttribute" | "DefaultComparerAttribute" -> true
                        | _ -> false)
                if not marks.IsEmpty then
                    let risk = if marks.Length = list.Attributes.Length then "" else "mixed F# attributes"
                    add list.Range "mark" owner risk

        let visit () path node =
            let owner =
                path |> List.choose (function
                    | SyntaxNode.SynBinding b -> Some(bindingName b)
                    | SyntaxNode.SynModuleOrNamespace (SynModuleOrNamespace(longId = ids))
                    | SyntaxNode.SynModule (SynModuleDecl.NestedModule(moduleInfo = SynComponentInfo(longId = ids))) ->
                        Some(ids |> List.map _.idText |> String.concat ".")
                    | SyntaxNode.SynTypeDefn (SynTypeDefn(typeInfo = SynComponentInfo(longId = ids))) ->
                        Some((List.last ids).idText)
                    | _ -> None)
                |> List.rev |> String.concat "."
            match node with
            | SyntaxNode.SynModule (SynModuleDecl.Open(SynOpenDeclTarget.ModuleOrNamespace(id, _), r))
                when name id = "System.Diagnostics.Contracts" ->
                add r "import" owner ""
            | SyntaxNode.SynModule (SynModuleDecl.Open _) -> ()
            | SyntaxNode.SynModule (SynModuleDecl.Types _)
                when Regex.IsMatch(source.GetSubTextFromRange node.Range,
                                   @"^type\s+NoAllocAttribute\(\)\s*=\s*inherit\s+(System\.)?Attribute\(\)$") ->
                add node.Range "helper" "NoAllocAttribute" ""
            | SyntaxNode.SynModule _ -> add node.Range "declaration" owner ""
            | SyntaxNode.SynBinding (SynBinding(attributes = attrs; expr = body; headPat = pat) as b) ->
                let key = (owner + "." + bindingName b).TrimStart('.')
                let r = b.RangeOfBindingWithRhs
                add r "member" key ""
                let names = attrs |> List.collect _.Attributes |> List.map (fun a -> name a.TypeName)
                let isInvariant = function "ContractInvariantMethod" | "ContractInvariantMethodAttribute" -> true | _ -> false
                let isSpec = function "Prove" | "ProveAttribute" | "ProveFails" | "ProveFailsAttribute" -> true | _ -> false
                let invariant = List.exists isInvariant names
                if invariant || List.exists isSpec names then
                    let risk =
                        match pat, path with
                        | _ when bindingName b = "new" -> "proof attribute on a constructor"
                        | _ when invariant && shadowed.Contains("Contract") -> "Contract is also declared in this file"
                        | _ when names |> List.exists (fun a -> not (isSpec a || isInvariant a ||
                             List.contains a ["NoAlloc"; "NoAllocAttribute"; "SeparateInputs"; "SeparateInputsAttribute"])) ->
                            "proof binding also has non-proof attributes"
                        | _ when invariant && not (onlyInvariants body) -> "invariant contains other statements"
                        | SynPat.LongIdent _, SyntaxNode.SynModule(SynModuleDecl.Let(bindings = [_])) :: _
                        | SynPat.LongIdent _, SyntaxNode.SynMemberDefn _ :: _ -> ""
                        | _ -> "expected a standalone proof function"
                    add r (if invariant then "invariant" else "spec") key risk
                else attributes attrs key
            | SyntaxNode.SynPat (SynPat.Attrib(attributes = attrs)) -> attributes attrs owner
            | SyntaxNode.SynExpr (SynExpr.App(_, _, fn, _, r)) ->
                let full = functionName fn
                let prefix = "System.Diagnostics.Contracts."
                let short = if full.StartsWith(prefix, StringComparison.Ordinal) then full[prefix.Length..] else full
                match short with
                | "Contract.Requires" | "Contract.Ensures" | "Contract.Invariant"
                | "Contract.EndContractBlock" | "Contract.Assert" | "Contract.Assume"
                | "Prove.Assume" | "Prove.Decreases" | "Prove.Invariant" | "Prove.UpTo"
                | "Prove.Modifies" | "Prove.EnsuresPermutation" ->
                    // A single 'do Contract.Requires(...)' owns the entire do
                    // binding. In a sequence only remove the call itself.
                    let initializer =
                        match path with
                        | SyntaxNode.SynBinding (SynBinding(kind = SynBindingKind.Do; expr = body; attributes = []) as b)
                          :: SyntaxNode.SynMemberDefn (SynMemberDefn.LetBindings _) :: _ when body.Range = r ->
                            Some b.RangeOfBindingWithRhs
                        | _ -> None
                    let risk =
                        match path with
                        | _ when shadowed.Contains(full.Split('.')[0]) -> "the proof name is also declared in this file"
                        | _ when not imported && full.StartsWith("Contract.", StringComparison.Ordinal) ->
                            "cannot identify Contract without a System.Diagnostics.Contracts import"
                        | _ when short = "Contract.Assert" || short = "Contract.Assume" -> "possibly executable runtime contract"
                        | _ when short = "Contract.Requires" && (match fn with SynExpr.TypeApp _ -> true | _ -> false) ->
                            "possibly executable runtime contract"
                        | SyntaxNode.SynExpr (SynExpr.Sequential(isTrueSeq = true; expr1 = first)) :: _
                            when first.Range = r -> ""
                        | _ when initializer.IsSome -> ""
                        | _ -> "proof call is not a standalone statement before another expression"
                    let kind = if short.StartsWith("Contract.", StringComparison.Ordinal) then "contract" else "proof"
                    add (defaultArg initializer r) kind owner risk
                | _ when not (knownFunction short) ->
                    match fn with
                    | SynExpr.App(_, true, _, _, _) -> () // second half of an infix operator
                    | _ -> add r "effect" owner ""
                | _ -> ()
            | SyntaxNode.SynExpr (SynExpr.LongIdentSet _ | SynExpr.Set _ | SynExpr.DotSet _
                                | SynExpr.DotIndexedSet _ | SynExpr.New _ | SynExpr.DoBang _
                                | SynExpr.While _ | SynExpr.For _ | SynExpr.ForEach _) ->
                add node.Range "effect" owner ""
            | _ -> ()
        ParsedInput.fold visit () parsed.ParseTree
        parts.ToArray()
