open Mono.Cecil
open Mono.Cecil.Cil

// Keep the same pool methods and signatures, but keep all blocks on reset.
let library = AssemblyDefinition.ReadAssembly(fsi.CommandLineArgs[1])
let pool = library.MainModule.GetType("Arena").NestedTypes |> Seq.find (fun t -> t.Name = "TemporaryPool")
let prepare = pool.Methods |> Seq.find (fun m -> m.Name = "Prepare")
let reset = prepare.Body.Instructions |> Seq.find (fun i ->
    i.OpCode = OpCodes.Call && (i.Operand :?> MethodReference).Name = "Reset")
if reset.Previous.OpCode <> OpCodes.Ldc_I4_0 then failwith "Expected Reset(false)"
reset.Previous.OpCode <- OpCodes.Ldc_I4_1
library.Write(fsi.CommandLineArgs[2])
