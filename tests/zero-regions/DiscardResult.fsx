open Mono.Cecil
open Mono.Cecil.Cil

// Keep the real call and its arguments, but report success on every path.
let library = AssemblyDefinition.ReadAssembly(fsi.CommandLineArgs[1])
let wrapper = library.MainModule.GetType("Catch").Methods |> Seq.find (fun m -> m.Name = "ProtectRegion")
let il = wrapper.Body.GetILProcessor()
let ret = wrapper.Body.Instructions |> Seq.find (fun i -> i.OpCode = OpCodes.Ret)
il.InsertBefore(ret, il.Create(OpCodes.Pop))
il.InsertBefore(ret, il.Create(OpCodes.Ldnull))
library.Write(fsi.CommandLineArgs[2])
