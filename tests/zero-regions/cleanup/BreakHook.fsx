open Mono.Cecil
open Mono.Cecil.Cil

// Mutate only proof inputs. Never execute a damaged library.
let lib = AssemblyDefinition.ReadAssembly(fsi.CommandLineArgs[1])
let body owner name =
    let t = lib.MainModule.GetType(owner : string)
    (t.Methods |> Seq.find (fun m -> m.Name = name)).Body
let named op name (i: Instruction) =
    i.OpCode = op && (i.Operand :?> MemberReference).Name = name
let recover = body "Catch" "Recover"

match fsi.CommandLineArgs[3] with
| "tracker" ->
    let source = recover.Instructions |> Seq.find (named OpCodes.Stsfld "s_instance")
    recover.GetILProcessor().Replace(source.Previous, Instruction.Create(OpCodes.Ldnull))
| "scratch" ->
    let scratch = body "Arena" "ScratchAfterCatch"
    let depth = scratch.Instructions |> Seq.find (named OpCodes.Stfld "Depth")
    scratch.GetILProcessor().Replace(depth.Previous, Instruction.Create(OpCodes.Ldc_I4_0))
| "locks" ->
    let listing = body "Catch" "Listing"
    let includeRegions = listing.Instructions |> Seq.find (fun i -> i.OpCode = OpCodes.Ldarg_1)
    listing.GetILProcessor().Replace(includeRegions, Instruction.Create(OpCodes.Ldc_I4_0))
| _ -> failwith "unknown mutation"
lib.Write(fsi.CommandLineArgs[2])
