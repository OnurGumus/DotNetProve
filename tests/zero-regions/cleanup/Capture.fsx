open Mono.Cecil
open Mono.Cecil.Cil

// The SDK temporary checker rejects captured callbacks. Exercise the prover
// independently on a copy of the rewritten IL. Never run the modified binary.
let assembly = AssemblyDefinition.ReadAssembly(fsi.CommandLineArgs[1])
let calls =
    assembly.MainModule.GetType("RegionChecks").Methods
    |> Seq.filter (fun m -> m.HasBody)
    |> Seq.collect (fun m -> m.Body.Instructions)
    |> Seq.filter (fun i -> i.OpCode = OpCodes.Call)
let target (i: Instruction) = i.Operand :?> MethodReference
let run =
    calls
    |> Seq.map target
    |> Seq.find (fun m -> m.DeclaringType.Name = "Temporary" && m.Name = "Run")
let wrapper =
    calls
    |> Seq.filter (fun i -> (target i).DeclaringType.Name = "RegionChecks" && (target i).Name = "Invoke")
    |> Seq.exactlyOne
wrapper.Operand <- run
let methodNamed name =
    assembly.MainModule.GetType("RegionChecks").Methods |> Seq.find (fun m -> m.Name = name)
let expectation =
    (methodNamed "WrongHelper").CustomAttributes
    |> Seq.find (fun a -> a.AttributeType.Name = "ProveFailsAttribute")
(methodNamed "WrongTemporaryLock").CustomAttributes.Add(expectation)
assembly.Write(fsi.CommandLineArgs[2])
