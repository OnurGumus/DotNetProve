open Mono.Cecil
open Mono.Cecil.Cil

// Keep the public wrappers and callbacks intact. Change a single decision
// or value inside the SDK implementation in each proof-only test copy.
let library = AssemblyDefinition.ReadAssembly(fsi.CommandLineArgs[1])
let methodOf owner name =
    library.MainModule.GetType(owner).Methods |> Seq.find (fun m -> m.Name = name)
let body owner name = (methodOf owner name).Body.Instructions
let replace (i: Instruction) expected replacement =
    if i.OpCode <> expected then failwithf "Unexpected instruction %O" i
    i.OpCode <- replacement
    i.Operand <- null
let store field =
    body "Arena" "ScratchAfterCatch" |> Seq.find (fun i ->
        i.OpCode = OpCodes.Stfld && (i.Operand :?> FieldReference).Name = field)
match fsi.CommandLineArgs[3] with
| "Depth" -> replace (store "Depth").Previous OpCodes.Ldarg_3 OpCodes.Ldc_I4_0
| "Buffer" -> replace (store "Buffer").Previous OpCodes.Ldarg_1 OpCodes.Ldarg_0
| "Leave" ->
    let decrement = body "Arena" "LeaveScratch" |> Seq.find (fun i -> i.OpCode = OpCodes.Sub)
    replace decrement OpCodes.Sub OpCodes.Add
| "Empty" ->
    let clear = body "Arena" "EmptyOwnScratch" |> Seq.find (fun i -> i.OpCode = OpCodes.Ldc_I4_1)
    replace clear OpCodes.Ldc_I4_1 OpCodes.Ldc_I4_0
| "Snapshot" ->
    let after = body "Catch" "Recover" |> Seq.find (fun i ->
        i.OpCode = OpCodes.Callvirt && (i.Operand :?> MethodReference).Name = "After")
    replace after.Previous OpCodes.Ldloc_S OpCodes.Ldc_I4_0
| "Dispose" ->
    let borrowed = body "Temporary/Scope" "Dispose" |> Seq.findBack (fun i -> i.OpCode = OpCodes.Brtrue_S)
    borrowed.OpCode <- OpCodes.Brfalse_S
| "Promotion" ->
    let save = body "Catch" "CloseTemporary" |> Seq.find (fun i -> i.OpCode = OpCodes.Starg_S)
    replace save OpCodes.Starg_S OpCodes.Pop
| "Return" ->
    let pooled = body "Catch" "CloseTemporary" |> Seq.findBack (fun i -> i.OpCode = OpCodes.Brfalse_S)
    pooled.OpCode <- OpCodes.Brtrue_S
| "Track" ->
    // Overwrite the head with null instead of publishing the new ticket.
    let publish = body "Catch" "Track" |> Seq.find (fun i ->
        i.OpCode = OpCodes.Stfld && (i.Operand :?> FieldReference).Name = "Handles")
    replace publish.Previous OpCodes.Ldloc_1 OpCodes.Ldc_I4_0
    let processor = (methodOf "Catch" "Track").Body.GetILProcessor()
    processor.InsertBefore(publish, processor.Create(OpCodes.Conv_U))
| "Tickets" ->
    let loop = body "Catch" "CloseAll" |> Seq.findBack (fun i -> i.OpCode = OpCodes.Bne_Un)
    loop.OpCode <- OpCodes.Beq
| change -> failwithf "Unknown cleanup change %s" change
library.Write(fsi.CommandLineArgs[2])
