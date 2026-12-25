open Mono.Cecil
open Mono.Cecil.Cil

// Preserve the callback, but drop the previous buffer during cleanup.
let library = AssemblyDefinition.ReadAssembly(fsi.CommandLineArgs[1])
let scratch =
    library.MainModule.GetType("Arena").Methods
    |> Seq.find (fun m -> m.Name = "ScratchOnStack" && not m.HasGenericParameters)
let leave = scratch.Body.Instructions |> Seq.find (fun i ->
    i.OpCode = OpCodes.Call && (i.Operand :?> MethodReference).Name = "LeaveBuffer")
if leave.Previous.OpCode <> OpCodes.Ldloc_2 then failwith "Expected previous buffer"
leave.Previous.OpCode <- OpCodes.Ldc_I4_0
let il = scratch.Body.GetILProcessor()
il.InsertBefore(leave, il.Create(OpCodes.Conv_U))
library.Write(fsi.CommandLineArgs[2])
