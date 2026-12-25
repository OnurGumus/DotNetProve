open Mono.Cecil
open Mono.Cecil.Cil

// Alter the prover's input only. Never execute the modified SDK.
let library = AssemblyDefinition.ReadAssembly(fsi.CommandLineArgs[1])
let arena = library.MainModule.GetType("Arena")
let pool = arena.NestedTypes |> Seq.find (fun t -> t.Name = "TemporaryPool")
let body (owner: TypeDefinition) name =
    (owner.Methods |> Seq.find (fun m -> m.Name = name)).Body

match fsi.CommandLineArgs[3] with
| "Pool" ->
    let prepare = body pool "Prepare"
    let reset = prepare.Instructions |> Seq.find (fun i ->
        i.OpCode = OpCodes.Call && (i.Operand :?> MethodReference).Name = "Reset")
    if reset.Previous.OpCode <> OpCodes.Ldc_I4_0 then failwith "Expected Reset(false)"
    reset.Previous.OpCode <- OpCodes.Ldc_I4_1
| "CapacityOf" | "CapacityGetter" as change ->
    let getter = if change = "CapacityOf" then body pool "CapacityOf" else body arena "get_Capacity"
    getter.Instructions.Clear()
    let il = getter.GetILProcessor()
    il.Emit(OpCodes.Ldc_I4_0)
    il.Emit(OpCodes.Conv_U)
    il.Emit(OpCodes.Ret)
| "Claim" ->
    // Keep the allocation suffix intact but return an empty arena first.
    let claim = body pool "Claim"
    let il = claim.GetILProcessor()
    let first = claim.Instructions[0]
    let local = claim.Variables[0]
    il.InsertBefore(first, il.Create(OpCodes.Ldloca_S, local))
    il.InsertBefore(first, il.Create(OpCodes.Initobj, arena))
    il.InsertBefore(first, il.Create(OpCodes.Ldloc_0))
    il.InsertBefore(first, il.Create(OpCodes.Ret))
| "ClaimBranch" ->
    // On an empty slot, jump to the reuse path instead of allocating.
    let claim = body pool "Claim"
    let branch = claim.Instructions[1]
    if branch.OpCode <> OpCodes.Brfalse_S then failwith "Expected empty slot branch"
    branch.Operand <- claim.Instructions[2]
| change -> failwithf "Unexpected mutation %s" change
library.Write(fsi.CommandLineArgs[2])
