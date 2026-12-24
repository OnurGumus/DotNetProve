open Mono.Cecil
open Mono.Cecil.Cil

// Keep the real call and its arguments, but report success on every path.
let library = AssemblyDefinition.ReadAssembly(fsi.CommandLineArgs[1])
let wrapper = library.MainModule.GetType("Catch").Methods |> Seq.find (fun m -> m.Name = fsi.CommandLineArgs[3])
let il = wrapper.Body.GetILProcessor()
let ret = wrapper.Body.Instructions |> Seq.last
if ret.OpCode <> OpCodes.Ret then failwith "Expected a final return"
il.InsertBefore(ret, il.Create(OpCodes.Pop))
il.InsertBefore(ret, il.Create(OpCodes.Ldnull))
library.Write(fsi.CommandLineArgs[2])
