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

    // With 'open type', even an unqualified name can invoke a getter.
    // Accept only bindings whose scope includes this argument.
    let private localValue path (id: Ident) =
        let rec binds = function
            | SynPat.Named(ident = SynIdent(bound, _)) -> bound.idText = id.idText
            | SynPat.Typed(pat = pat) | SynPat.Paren(pat = pat) | SynPat.Attrib(pat = pat) -> binds pat
            | SynPat.Tuple(elementPats = pats) -> List.exists binds pats
            | SynPat.LongIdent(argPats = SynArgPats.Pats args) -> List.exists binds args
            | _ -> false
        path |> List.exists (function
            | SyntaxNode.SynBinding (SynBinding(headPat = SynPat.LongIdent(argPats = SynArgPats.Pats args); expr = body))
                when Range.rangeContainsRange body.Range id.idRange -> List.exists binds args
            | SyntaxNode.SynExpr (SynExpr.Lambda(parsedData = Some(args, body)))
                when Range.rangeContainsRange body.Range id.idRange -> List.exists binds args
            | SyntaxNode.SynMatchClause (SynMatchClause(pat = pat; resultExpr = body))
                when Range.rangeContainsRange body.Range id.idRange -> binds pat
            | SyntaxNode.SynExpr (SynExpr.LetOrUse binding)
                when Range.rangeContainsRange binding.Body.Range id.idRange ->
                // A local function's parameters are scoped to its own RHS.
                binding.Bindings |> List.exists (function
                    | SynBinding(headPat = SynPat.LongIdent _) -> false
                    | SynBinding(headPat = pat) -> binds pat)
            | _ -> false)

    let rec private simpleCallArguments path sequence = function
        | SynExpr.Paren(expr = inner) -> simpleCallArguments path sequence inner
        | SynExpr.Tuple(exprs = args) -> List.forall (simpleCallArguments path sequence) args
        | SynExpr.App(funcExpr = fn; argExpr = arg) when sequence && functionName fn = "Prove.Call" ->
            simpleCallArguments path false arg
        | SynExpr.Ident id -> localValue path id
        | SynExpr.Const _ -> true
        | _ -> false

    let private knownFunction (fn: string) =
        match fn with
        | "op_Equality" | "op_Inequality" | "op_LessThan" | "op_GreaterThan"
        | "op_LessThanOrEqual" | "op_GreaterThanOrEqual" | "op_BooleanAnd" | "op_BooleanOr"
        | "op_Addition" | "op_Subtraction" | "op_Multiply" | "op_Division" | "op_Modulus" | "op_UnaryNegation"
        | "int" | "int64" | "uint" | "uint64" | "byte" | "float" | "not" | "isNull" | "box"
        | "Contract.Result" | "Contract.OldValue" | "Contract.ForAll" | "Contract.Exists"
        | "Prove.LengthBetween" | "Prove.AllBetween" -> true
        | _ -> false

    let rec private onlyInvariants = function
        | SynExpr.Sequential(expr1 = a; expr2 = b) -> onlyInvariants a && onlyInvariants b
        | SynExpr.App(funcExpr = fn) ->
            match functionName fn with
            | "Contract.Invariant" | "System.Diagnostics.Contracts.Contract.Invariant" -> true
            | _ -> false
        | _ -> false

    // ProveFails can mark a real factory or a mutating method as well as a
    // Boolean spec. Fail closed when the return shape needs type inference.
    let private booleanType = function
        | SynType.LongIdent id -> name id = "bool" || name id = "System.Boolean"
        | _ -> false

    let rec private booleanResult = function
        | SynExpr.Const(SynConst.Bool _, _) -> true
        | SynExpr.Typed(targetType = ty) -> booleanType ty
        | SynExpr.Paren(expr = inner) | SynExpr.Sequential(expr2 = inner) -> booleanResult inner
        | SynExpr.LetOrUse binding -> booleanResult binding.Body
        | SynExpr.IfThenElse(thenExpr = yes; elseExpr = Some no) -> booleanResult yes && booleanResult no
        | SynExpr.App(funcExpr = SynExpr.App(isInfix = true; funcExpr = op)) ->
            match functionName op with
            | "op_Equality" | "op_Inequality" | "op_LessThan" | "op_GreaterThan"
            | "op_LessThanOrEqual" | "op_GreaterThanOrEqual" | "op_BooleanAnd" | "op_BooleanOr" -> true
            | _ -> false
        | _ -> false

    let private isInvariant = function "ContractInvariantMethod" | "ContractInvariantMethodAttribute" -> true | _ -> false
    let private isTable = function "DecisionTable" | "DecisionTableAttribute" -> true | _ -> false
    let private isSpec = function "Prove" | "ProveAttribute" | "ProveFails" | "ProveFailsAttribute"
                                | "ConcurrentProve" | "ConcurrentProveAttribute"
                                | "Aggregate" | "AggregateAttribute"
                                | "StateMachine" | "StateMachineAttribute"
                                | "Reachable" | "ReachableAttribute"
                                | "AssumeContract" | "AssumeContractAttribute" | "ContractModel" | "ContractModelAttribute"
                                | "StatefulModel" | "StatefulModelAttribute" -> true | a -> isTable a
    let rec private endsInRule = function
        | SynExpr.Sequential(expr2 = last) | SynExpr.Typed(expr = last) -> endsInRule last
        | SynExpr.Paren(expr = inner) -> endsInRule inner
        | SynExpr.IfThenElse(thenExpr = yes; elseExpr = Some no) -> endsInRule yes && endsInRule no
        | SynExpr.LetOrUse binding -> endsInRule binding.Body
        | SynExpr.App(funcExpr = fn) -> functionName fn = "Prove.Rule"
        | _ -> false
    let private attrNames (attrs: SynAttributes) = attrs |> List.collect _.Attributes |> List.map (fun a -> name a.TypeName)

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
            if id.idText = "Contract" || id.idText = "Prove" || id.idText = "nameof" || knownFunction id.idText then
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

        let isMark attribute =
            match attribute with
            | "Trusted" | "TrustedAttribute" | "Impure" | "ImpureAttribute"
            | "NoAlloc" | "NoEscape" | "NoOverflow" | "NoThrow" | "MustThrow" | "Throws" | "EquivalentTo" | "Deterministic" | "OpaqueDeterministic" | "SeparateInputs" | "DefaultComparer"
            | "NoAllocAttribute" | "NoEscapeAttribute" | "NoOverflowAttribute" | "NoThrowAttribute" | "MustThrowAttribute" | "ThrowsAttribute" | "EquivalentToAttribute" | "DeterministicAttribute" | "OpaqueDeterministicAttribute" | "SeparateInputsAttribute" | "DefaultComparerAttribute" -> true
            | "CheckOwnership" | "Owned" | "OwnedElements" | "Borrowed" | "BorrowedMut" | "BorrowedFrom" | "BorrowedMutFrom"
            | "CheckOwnershipAttribute" | "OwnedAttribute" | "OwnedElementsAttribute" | "BorrowedAttribute" | "BorrowedMutAttribute" | "BorrowedFromAttribute" | "BorrowedMutFromAttribute" -> true
            | _ -> false
        let attributes (lists: SynAttributes) owner =
            for list in lists do
                let marks = list.Attributes |> List.filter (fun a -> isMark (name a.TypeName))
                if not marks.IsEmpty then
                    let risk = if marks.Length = list.Attributes.Length then "" else "mixed F# attributes"
                    add list.Range "mark" owner risk

        let rec inModelHint = function
            | SyntaxNode.SynExpr (SynExpr.Paren _) :: rest -> inModelHint rest
            | SyntaxNode.SynExpr (SynExpr.App(funcExpr = fn)) :: _ -> functionName fn = "Prove.UseContract"
            | _ -> false

        let rec inSequence = function
            | SyntaxNode.SynExpr (SynExpr.Paren _ | SynExpr.Tuple _) :: rest -> inSequence rest
            | SyntaxNode.SynExpr (SynExpr.App(funcExpr = fn)) :: _ -> functionName fn = "Prove.CalledInSequence"
            | _ -> false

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
                                   @"^type\s+(?:No(?:Alloc|Escape|Overflow)|Deterministic)Attribute\(\)\s*=\s*inherit\s+(System\.)?Attribute\(\)$") ->
                let helper = Regex.Match(source.GetSubTextFromRange node.Range, @"\w+Attribute").Value
                add node.Range "helper" helper ""
            | SyntaxNode.SynModule _ -> add node.Range "declaration" owner ""
            | SyntaxNode.SynMemberDefn (SynMemberDefn.ImplicitCtor(attributes = attrs)) ->
                if attrNames attrs |> List.exists (fun a -> isSpec a || isInvariant a) then
                    add node.Range "unsupported" owner "proof attribute on a constructor"
                else attributes attrs owner
            | SyntaxNode.SynBinding (SynBinding(attributes = attrs; expr = body; headPat = pat;
                                                valData = SynValData(memberFlags = flags; valInfo = SynValInfo(returnInfo = SynArgInfo(attributes = returned)));
                                                returnInfo = ret) as b) ->
                let key = (owner + "." + bindingName b).TrimStart('.')
                let r = b.RangeOfBindingWithRhs
                add r "member" key ""
                let names = attrNames attrs
                let invariant = List.exists isInvariant names
                if invariant || List.exists isSpec names then
                    let table = List.exists isTable names && endsInRule body
                    let contract = names |> List.exists (fun a -> a = "AssumeContract" || a = "AssumeContractAttribute" || a = "ContractModel" || a = "ContractModelAttribute" || a = "StatefulModel" || a = "StatefulModelAttribute")
                    let boolean =
                        match ret with
                        | Some (SynBindingReturnInfo(typeName = ty)) -> booleanType ty
                        | None -> booleanResult body
                    let risk =
                        match pat, path with
                        | _ when bindingName b = "new" -> "proof attribute on a constructor"
                        | _ when not invariant && ((flags |> Option.exists _.IsInstance) || (not boolean && not table && not contract)) ->
                            "expected a static Boolean proof function (use an explicit bool result for an inferred spec)"
                        | _ when invariant && shadowed.Contains("Contract") -> "Contract is also declared in this file"
                        | _ when names |> List.exists (fun a -> not (isSpec a || isInvariant a || a = "Invariant" || a = "InvariantAttribute" ||
                             List.contains a ["Trusted"; "TrustedAttribute"; "Impure"; "ImpureAttribute"; "NoAlloc"; "NoAllocAttribute"; "NoOverflow"; "NoOverflowAttribute"; "NoThrow"; "NoThrowAttribute"; "MustThrow"; "MustThrowAttribute"; "Throws"; "ThrowsAttribute"; "EquivalentTo"; "EquivalentToAttribute"; "Deterministic"; "DeterministicAttribute"; "OpaqueDeterministic"; "OpaqueDeterministicAttribute"; "NoEscape"; "NoEscapeAttribute"; "SeparateInputs"; "SeparateInputsAttribute"])) ->
                            "proof binding also has non-proof attributes"
                        | _ when invariant && not (onlyInvariants body) -> "invariant contains other statements"
                        | SynPat.LongIdent _, SyntaxNode.SynModule(SynModuleDecl.Let(bindings = [_])) :: _
                        | SynPat.LongIdent _, SyntaxNode.SynMemberDefn _ :: _ -> ""
                        | _ -> "expected a standalone proof function"
                    add r (if invariant then "invariant" else "spec") key risk
                else
                    attributes attrs key
                    // The parser keeps [<return: ...>] with the result, and
                    // that list's range leaves out its brackets.
                    for list in returned do
                        let first, last = offset list.Range.Start, offset list.Range.End
                        let opened = text.LastIndexOf("[<", first, StringComparison.Ordinal)
                        let closed = text.IndexOf(">]", last, StringComparison.Ordinal)
                        if not (list.Attributes |> List.forall (fun a -> isMark (name a.TypeName))) then
                            if list.Attributes |> List.exists (fun a -> isMark (name a.TypeName)) then
                                add list.Range "mark" key "mixed F# attributes"
                        elif opened < 0 || closed < 0 || text.Substring(opened + 2, first - opened - 2).Trim() <> ""
                             || text.Substring(last, closed - last).Trim() <> "" then
                            add list.Range "mark" key "cannot locate the return attribute brackets"
                        else parts.Add(Part(opened, closed + 2, "mark", key, ""))
            | SyntaxNode.SynPat (SynPat.Attrib(attributes = attrs)) -> attributes attrs owner
            // An owned field can sit in a record or in a class. The fold
            // does not visit a class field as a member of its own.
            | SyntaxNode.SynTypeDefn (SynTypeDefn(typeRepr = repr)) ->
                let fields =
                    match repr with
                    | SynTypeDefnRepr.Simple(SynTypeDefnSimpleRepr.Record(recordFields = fields), _) -> fields
                    | SynTypeDefnRepr.ObjectModel(members = members) ->
                        members |> List.choose (function SynMemberDefn.ValField(fieldInfo = field) -> Some field | _ -> None)
                    | _ -> []
                for SynField(attributes = attrs) in fields do attributes attrs owner
            | SyntaxNode.SynExpr (SynExpr.App(_, _, fn, arg, r)) ->
                let full = functionName fn
                let prefix = "System.Diagnostics.Contracts."
                let short =
                    if full.StartsWith(prefix + "Contract.", StringComparison.Ordinal) then full[prefix.Length..]
                    else full
                match short with
                | "Contract.Requires" | "Contract.Ensures" | "Contract.Invariant"
                | "Contract.EndContractBlock" | "Contract.Assert" | "Contract.Assume"
                | "Prove.Rule" | "Prove.Assume" | "Prove.UseContract" | "Prove.Decreases" | "Prove.Invariant" | "Prove.UpTo"
                | "Prove.CalledExactlyOnce" | "Prove.CalledExactly" | "Prove.CalledBefore" | "Prove.NeverCalled" | "Prove.CalledInSequence"
                | "Prove.CalledWith" | "Prove.AlwaysCalledWith" | "Prove.NeverCalledWith"
                | "Prove.Modifies" | "Prove.ReadOnly" | "Prove.EnsuresPermutation" ->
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
                        | _ when (short = "Prove.CalledWith" || short = "Prove.AlwaysCalledWith" ||
                                  short = "Prove.NeverCalledWith" || short = "Prove.CalledInSequence") &&
                                 not (simpleCallArguments path (short = "Prove.CalledInSequence") arg) ->
                            "call check argument may have side effects. Store the value in a local before the check"
                        | SyntaxNode.SynExpr (SynExpr.Sequential(isTrueSeq = true; expr1 = first)) :: _
                            when first.Range = r -> ""
                        | _ when initializer.IsSome -> ""
                        | _ -> "proof call is not a standalone statement before another expression"
                    let kind = if short.StartsWith("Contract.", StringComparison.Ordinal) then "contract" else "proof"
                    add (defaultArg initializer r) kind owner risk
                | _ when shadowed.Contains(full) || shadowed.Contains(full.Split('.')[0]) ->
                    add r "effect" owner ""
                | "nameof" when inModelHint path && (match arg with SynExpr.Ident _ -> true | _ -> false) -> ()
                | "Prove.Call" when inSequence path -> ()
                | _ when not (knownFunction short) ->
                    match fn with
                    | SynExpr.App(_, true, _, _, _) -> () // second half of an infix operator
                    | _ -> add r "effect" owner ""
                | _ -> ()
            | SyntaxNode.SynExpr (SynExpr.LetOrUse binding) when binding.IsUse || binding.IsBang ->
                add node.Range "effect" owner ""
            | SyntaxNode.SynExpr (SynExpr.ObjExpr _ | SynExpr.Assert _ | SynExpr.LongIdentSet _ | SynExpr.Set _ | SynExpr.DotSet _
                                | SynExpr.DotIndexedSet _ | SynExpr.New _ | SynExpr.DoBang _
                                | SynExpr.While _ | SynExpr.For _ | SynExpr.ForEach _) ->
                add node.Range "effect" owner ""
            | _ -> ()
        ParsedInput.fold visit () parsed.ParseTree
        parts.ToArray()
