open Mono.Cecil
open Mono.Cecil.Cil

let library = AssemblyDefinition.ReadAssembly(fsi.CommandLineArgs[1])
let methodOf owner name =
    library.MainModule.GetType(owner).Methods |> Seq.find (fun m -> m.Name = name)
match fsi.CommandLineArgs[3] with
| "Locks" ->
    // Turn every mark into a cleanup mark, so handlers inherit locks on a throw.
    let recover = methodOf "Catch" "Recover"
    let cleanup = recover.Body.Instructions |> Seq.filter (fun i -> i.OpCode = OpCodes.Ldarg_3) |> Seq.exactlyOne
    cleanup.OpCode <- OpCodes.Ldc_I4_1
| "Reenter" ->
    // Count the recursion but omit its log entry.
    let take = methodOf "LockOwner" "TryTake"
    let track = take.Body.Instructions |> Seq.find (fun i ->
        i.OpCode = OpCodes.Call && (i.Operand :?> MethodReference).Name = "Track")
    track.OpCode <- OpCodes.Pop
    track.Operand <- null
| "Growth" ->
    // Copy all but the first overflow entry after a resize.
    let push = methodOf "Catch" "Push"
    let start = push.Body.Instructions |> Seq.find (fun i -> i.OpCode = OpCodes.Stloc_3)
    if start.Previous.OpCode <> OpCodes.Ldc_I4_0 then failwith "Expected copy loop"
    start.Previous.OpCode <- OpCodes.Ldc_I4_1
| "Removal" ->
    // Remove a different lock instead of the newest matching acquisition.
    let leave = methodOf "Catch" "LeaveLock"
    let compare = leave.Body.Instructions |> Seq.find (fun i -> i.OpCode = OpCodes.Bne_Un_S)
    compare.OpCode <- OpCodes.Beq_S
| "Unwind" ->
    // Stop at index zero, leaving the oldest lock held.
    let finish = methodOf "Catch" "LocksAfter"
    let loop = finish.Body.Instructions |> Seq.find (fun i -> i.OpCode = OpCodes.Bge_S)
    loop.OpCode <- OpCodes.Bgt_S
| "Transfer" ->
    // Transfer every other acquisition to the outer mark.
    let finish = methodOf "Catch" "LocksAfter"
    let step = finish.Body.Instructions |> Seq.find (fun i -> i.OpCode = OpCodes.Add)
    if step.Previous.OpCode <> OpCodes.Ldc_I4_1 then failwith "Expected transfer loop"
    step.Previous.OpCode <- OpCodes.Ldc_I4_2
| "Scope" ->
    // Dispose the scope without releasing its gate.
    let dispose = methodOf "System.Threading.Lock/Scope" "Dispose"
    let exit = dispose.Body.Instructions |> Seq.find (fun i ->
        i.OpCode = OpCodes.Call && (i.Operand :?> MethodReference).Name = "Exit")
    exit.OpCode <- OpCodes.Pop
    exit.Operand <- null
| "Fiber" ->
    // Leave the queued callback pending.
    let run = methodOf "Fiber" "Run"
    run.Body.Instructions.Clear()
    run.Body.GetILProcessor().Emit(OpCodes.Ret)
| _ -> failwith "Unknown mutation"
library.Write(fsi.CommandLineArgs[2])
