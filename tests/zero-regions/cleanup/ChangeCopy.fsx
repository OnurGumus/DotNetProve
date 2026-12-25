open Mono.Cecil
open Mono.Cecil.Cil

// Keep the same wrapper, delegate and native calls. Only change which
// values flow between them. These copies are read by the prover only.
let library = AssemblyDefinition.ReadAssembly(fsi.CommandLineArgs[1])
let methodOf owner name =
    library.MainModule.GetType(owner).Methods |> Seq.find (fun m -> m.Name = name)
let body owner name = (methodOf owner name).Body.Instructions
let graph = body "Arena/GraphCopy"
let promote = body "Catch" "PromoteTemporary"
let change (op: Instruction) expected replacement =
    if op.OpCode <> expected then failwithf "Unexpected instruction %O" op
    op.OpCode <- replacement
let call name = Seq.find (fun (i: Instruction) ->
    i.OpCode = OpCodes.Call && (i.Operand :?> MethodReference).Name = name)

match fsi.CommandLineArgs[3] with
| "CopyResult" ->
    // Return the original local instead of the one passed by reference.
    let read = promote |> Seq.find (fun i -> i.OpCode = OpCodes.Ldfld)
    change read.Previous OpCodes.Ldloc_0 OpCodes.Ldloc_1
| "CopyFailure" ->
    let test = promote |> Seq.find (fun i -> i.OpCode = OpCodes.Brtrue_S)
    change test OpCodes.Brtrue_S OpCodes.Brfalse_S
| "CopyRoot" ->
    // Convert the original root address back to a reference.
    let copy = (methodOf "Arena" "CopyOut").Body
    let result = copy.Instructions |> Seq.findBack (fun i -> i.OpCode = OpCodes.Ldloca_S)
    if result.Operand <> copy.Variables[3] then failwith "Expected translated root"
    result.Operand <- copy.Variables[2]
| "CopyBytes" ->
    let destination = graph "CopyObject" |> Seq.find (fun i -> i.OpCode = OpCodes.Ldloc_2)
    change destination OpCodes.Ldloc_2 OpCodes.Ldarg_0
| "CopyQueue" ->
    let fields = graph "Run" |> call "Fields"
    change fields.Previous OpCodes.Ldc_I4_1 OpCodes.Ldc_I4_0
| "CopyField" ->
    // Inspect the field instead of translating the reference.
    let test = graph "Field" |> Seq.find (fun i -> i.OpCode = OpCodes.Brfalse_S)
    change test OpCodes.Brfalse_S OpCodes.Brtrue_S
| "CopyLength" ->
    let size = graph "SizeOf" |> Seq.find (fun i -> i.OpCode = OpCodes.Mul)
    change size OpCodes.Mul OpCodes.Add
| "CopyHash" ->
    // Keep the low 32 bits unchanged. Growth must use the same full
    // multiplier as lookup on both target widths.
    let multiplier = graph "Grow" |> Seq.find (fun i -> i.OpCode = OpCodes.Ldc_I8)
    multiplier.Operand <- box (unbox<int64> multiplier.Operand ^^^ (1L <<< 48))
| "CopySeen" | "CopyHit" as which ->
    let lookup = graph (if which = "CopySeen" then "Seen" else "Translate")
    let compare = lookup |> Seq.find (fun i -> i.OpCode = OpCodes.Bne_Un_S)
    change compare OpCodes.Bne_Un_S OpCodes.Beq_S
| "CopyProbe" ->
    let step = graph "Remember" |> Seq.find (fun i -> i.OpCode = OpCodes.Ldc_I4_1)
    change step OpCodes.Ldc_I4_1 OpCodes.Ldc_I4_2
| "CopyAlias" ->
    // Record the source object as its own copy, breaking aliases and cycles.
    let value = graph "Remember" |> Seq.find (fun i -> i.OpCode = OpCodes.Ldarg_2)
    change value OpCodes.Ldarg_2 OpCodes.Ldarg_1
| "CopyRehash" ->
    // Read the value from the wrong half of the old table.
    let offset = graph "Grow" |> Seq.find (fun i ->
        i.OpCode = OpCodes.Ldloc_1 && i.Previous.OpCode = OpCodes.Ldloc_0)
    change offset OpCodes.Ldloc_1 OpCodes.Ldloc_2
| "CopyGrow" ->
    let visit = graph "Grow" |> Seq.find (fun i -> i.OpCode = OpCodes.Blt_Un)
    change visit OpCodes.Blt_Un OpCodes.Bgt_Un
| "CopyResize" ->
    let factor = graph "Append" |> Seq.find (fun i -> i.OpCode = OpCodes.Ldc_I4_2)
    change factor OpCodes.Ldc_I4_2 OpCodes.Ldc_I4_1
| "CopyPending" ->
    let count = graph "Append" |> Seq.find (fun i -> i.OpCode = OpCodes.Ldc_I4_1)
    change count OpCodes.Ldc_I4_1 OpCodes.Ldc_I4_2
| "CopyPop" ->
    let pop = graph "Run" |> Seq.find (fun i -> i.OpCode = OpCodes.Sub)
    change pop OpCodes.Sub OpCodes.Add
| "CopyCollections" ->
    let visit = graph "Finish" |> Seq.find (fun i -> i.OpCode = OpCodes.Blt_Un_S)
    change visit OpCodes.Blt_Un_S OpCodes.Bgt_Un_S
| "CopyFree" ->
    let field name = graph "Free" |> Seq.find (fun i ->
        i.OpCode = OpCodes.Ldfld && (i.Operand :?> FieldReference).Name = name)
    (field "Pending").Operand <- (field "Slots").Operand
| name -> failwithf "Unknown copy change %s" name
library.Write(fsi.CommandLineArgs[2])
