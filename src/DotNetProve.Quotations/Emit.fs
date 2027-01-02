module internal DotNetProve.QuotationEmitter

open System
open System.Reflection
open System.Reflection.Emit
open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.Patterns

// The reader identifies the marker by name. Keep it private to the
// generated spec so FSI users need no annotation source in their session.
type internal ProveAttribute() = inherit Attribute()

exception UnsupportedExpression of string

let private reject reason = raise (UnsupportedExpression reason)

// Call matches witnessed calls too. A forwarding lambda must end in a
// plain call, since another witness could replace its arithmetic.
let private (|PlainCall|_|) = function
    | CallWithWitnesses _ -> None
    | Call(None, target, args) -> Some(target, args)
    | _ -> None

// Match closed methods, including their generic arguments. Checked.(+),
// overloaded operators and user-defined functions must never become IL add.
// F# can attach an implementation witness to arithmetic calls. Accept
// only the forwarding lambdas generated for our sample operators.
let private witness = function
    | CallWithWitnesses(None, _, implementation, [Lambda(a, Lambda(b, PlainCall(target, [Var x; Var y])))], _)
        when a = x && b = y && a <> b -> Some(implementation, target)
    | CallWithWitnesses(None, _, implementation, [Lambda(a, PlainCall(target, [Var x]))], _)
        when a = x -> Some(implementation, target)
    | CallWithWitnesses _ -> reject "Unsupported operator witness"
    | _ -> None

let private operations =
    let rec op (example: Expr) instructions =
        match example with
        | Lambda(_, body) -> op body instructions
        | Call(None, methodInfo, _) -> (methodInfo, witness example), instructions
        | _ -> failwith "Expected a quoted operator"
    let invert = [OpCodes.Ldc_I4_0; OpCodes.Ceq]
    dict [
        op <@ 1 + 2 @> [OpCodes.Add]
        op <@ 1 - 2 @> [OpCodes.Sub]
        op <@ fun (x: int) -> -x @> [OpCodes.Neg]
        op <@ 1 * 2 @> [OpCodes.Mul]
        op <@ 1 = 2 @> [OpCodes.Ceq]
        op <@ 1 <> 2 @> (OpCodes.Ceq :: invert)
        op <@ 1 < 2 @> [OpCodes.Clt]
        op <@ 1 > 2 @> [OpCodes.Cgt]
        op <@ 1 <= 2 @> (OpCodes.Cgt :: invert)
        op <@ 1 >= 2 @> (OpCodes.Clt :: invert)
        op <@ true = false @> [OpCodes.Ceq]
        op <@ true <> false @> (OpCodes.Ceq :: invert)
        op <@ not true @> invert
    ]

let private splitFunction (quotation: Expr) =
    let rec split inputs = function
        | Lambda(v, body) when not v.IsMutable && (v.Type = typeof<int> || v.Type = typeof<bool>) ->
            split (v :: inputs) body
        | (body: Expr) when (body.Type = typeof<int> || body.Type = typeof<bool>) && not inputs.IsEmpty -> List.rev inputs, body
        | _ -> reject "Expected a curried function over int or bool."

    let inputs, body = split [] quotation
    if inputs.Length > 65535 then reject "Too many parameters for a .NET method."
    if inputs |> List.exists (fun v -> String.IsNullOrWhiteSpace v.Name || v.Name |> Seq.exists Char.IsControl) then
        reject "Use named inputs without control characters."
    if (inputs |> List.distinctBy _.Name).Length <> inputs.Length then
        reject "Give each input a distinct name for the counterexample."

    inputs, body

let private emitBody (methodInfo: MethodBuilder) (inputs: Var list) (body: Expr)
                     (target: (MethodBuilder * Var) option) =
    let il = methodInfo.GetILGenerator()
    let parameters =
        inputs |> List.mapi (fun i v ->
            methodInfo.DefineParameter(i + 1, ParameterAttributes.None, v.Name) |> ignore
            v, fun () -> il.Emit(OpCodes.Ldarg, int16 i))

    let bind env (v: Var) =
        let local = il.DeclareLocal(v.Type)
        il.Emit(OpCodes.Stloc, local)
        (v, fun () -> il.Emit(OpCodes.Ldloc, local)) :: env

    let rec emit env (expr: Expr) =
        Runtime.CompilerServices.RuntimeHelpers.EnsureSufficientExecutionStack()
        if expr.Type <> typeof<int> && expr.Type <> typeof<bool> then
            reject $"Unsupported type {expr.Type}"
        match expr with
        | Value(:? int as n, _) -> il.Emit(OpCodes.Ldc_I4, n)
        | Value(:? bool as b, _) -> il.Emit(if b then OpCodes.Ldc_I4_1 else OpCodes.Ldc_I4_0)
        | Var v ->
            match List.tryFind (fun (key, _) -> key = v) env with
            | Some(_, load) -> load ()
            | None -> reject $"Unbound variable {v.Name}"
        | Let(v, value, rest) when not v.IsMutable ->
            emit env value
            emit (bind env v) rest
        | Application _ ->
            // A spliced curried lambda has one Application per argument.
            // Evaluate each argument in the caller's scope exactly once.
            let rec apply scope fn args =
                match fn, args with
                | Lambda(v, body), arg :: tail when not v.IsMutable ->
                    emit env arg
                    apply (bind scope v) body tail
                | _, [] -> emit scope fn
                | _ -> reject "Only direct applications of quoted lambdas are supported."
            let rec collect fn args =
                match fn with
                | Application(inner, arg) -> collect inner (arg :: args)
                | _ -> apply env fn args
            collect expr []
        | IfThenElse(condition, yes, no) ->
            let otherwise, doneLabel = il.DefineLabel(), il.DefineLabel()
            emit env condition
            il.Emit(OpCodes.Brfalse, otherwise)
            emit env yes
            il.Emit(OpCodes.Br, doneLabel)
            il.MarkLabel otherwise
            emit env no
            il.MarkLabel doneLabel
        | Call(None, methodInfo, args) ->
            match operations.TryGetValue((methodInfo, witness expr)) with
            | true, instructions ->
                List.iter (emit env) args
                List.iter (fun (code: OpCode) -> il.Emit code) instructions
            | _ -> reject $"Unsupported call to {methodInfo.DeclaringType}.{methodInfo.Name}"
        | PropertyGet(_, p, _) -> reject $"Unsupported property {p.Name}"
        | _ -> reject "Unsupported expression. Use immutable int and bool expressions."

    let scope =
        match target with
        | None -> parameters
        | Some (implementation, result) ->
            // Compute once, even when the postcondition uses the result twice.
            for _, load in parameters do load ()
            il.Emit(OpCodes.Call, implementation)
            bind parameters result
    emit scope body
    il.Emit OpCodes.Ret

let private emitAssembly (path: string) (implementation: Expr option) (property: Expr) =
    let args, body = splitFunction property
    if body.Type <> typeof<bool> then reject "Expected a Boolean property."
    let assembly = PersistedAssemblyBuilder(AssemblyName("Quotation"), typeof<obj>.Assembly)
    let framework = typeof<System.Runtime.Versioning.TargetFrameworkAttribute>
    assembly.SetCustomAttribute(CustomAttributeBuilder(framework.GetConstructor([|typeof<string>|]), [|".NETCoreApp,Version=v10.0"|]))
    let owner = assembly.DefineDynamicModule("Quotation").DefineType("Spec", TypeAttributes.Public)
    let define (name: string) (parameters: Var list) (returns: Type) =
        owner.DefineMethod(name, MethodAttributes.Public ||| MethodAttributes.Static,
                           returns, parameters |> List.map _.Type |> List.toArray)
    let inputs, target =
        match implementation with
        | None -> args, None
        | Some expr ->
            let inputs, code = splitFunction expr
            if List.map (fun (v: Var) -> v.Type) args <> (List.map (fun (v: Var) -> v.Type) inputs @ [code.Type]) then
                reject "The postcondition must take the implementation inputs followed by its result and return bool."
            let methodInfo = define "Implementation" inputs code.Type
            emitBody methodInfo inputs code None
            List.take inputs.Length args, Some(methodInfo, List.last args)

    let spec = define "Property" inputs typeof<bool>
    spec.SetCustomAttribute(CustomAttributeBuilder(typeof<ProveAttribute>.GetConstructor(Type.EmptyTypes), [||]))
    emitBody spec inputs body target
    owner.CreateType() |> ignore
    assembly.Save path
    let types = inputs |> List.map (fun v -> v.Type.Name) |> String.concat ","
    $"Spec::Property({types})Boolean"

let emitSpec path quotation = emitAssembly path None quotation
let emitMutationSpec path implementation property = emitAssembly path (Some implementation) property
