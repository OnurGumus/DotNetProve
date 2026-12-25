open System.IO
open Mono.Cecil
open Mono.Cecil.Cil

// Mutate only the selected core library, leaving the graph copier intact.
// These assemblies are metadata inputs to the prover and are never executed.
let exports = "System.Runtime.RuntimeExports"
let native = "System.Runtime.InteropServices.NativeMemory"
let mutate name owner methodName edit =
    use core = AssemblyDefinition.ReadAssembly(fsi.CommandLineArgs[1])
    let m = core.MainModule.GetType(owner).Methods |> Seq.find (fun m -> m.Name = methodName)
    edit m.Body.Instructions
    Directory.CreateDirectory(name) |> ignore
    core.Write(Path.Combine(name, "System.Private.CoreLib.dll"))

let first op = Seq.find (fun (i: Instruction) -> i.OpCode = op)
let replace op replacement instructions =
    let i = first op instructions
    i.OpCode <- replacement

mutate "ArrayLimit" exports "ArraySize" (replace OpCodes.Ble_Un_S OpCodes.Bge_Un_S)
mutate "ArrayProduct" exports "ArraySize" (fun ops ->
    // Change only the widened product on the 32-bit path.
    let mul = ops |> Seq.find (fun i -> i.OpCode = OpCodes.Mul && i.Previous.OpCode = OpCodes.Conv_U8)
    mul.OpCode <- OpCodes.Add)
mutate "ArrayLength" exports "NewArray" (fun ops ->
    let store = first OpCodes.Stind_I4 ops
    if store.Previous.OpCode <> OpCodes.Ldarg_1 then failwith "Expected array length"
    store.Previous.OpCode <- OpCodes.Ldc_I4_0)
mutate "TraceWords" "System.Runtime.ExceptionTrace" "AllocationSize" (fun ops ->
    let words = first OpCodes.Ldc_I4_S ops
    if unbox<sbyte> words.Operand <> 33y then failwith "Expected trace size"
    words.Operand <- box 32y)
mutate "BoxPadding" exports "RhpNewFastMisalign" (replace OpCodes.Ldc_I4_4 OpCodes.Ldc_I4_0)
mutate "AllocatorSize" exports "AllocateZeroed" (fun ops ->
    let request = ops |> Seq.find (fun i ->
        i.OpCode = OpCodes.Call && (i.Operand :?> MethodReference).Name = "Allocate")
    if request.Previous.OpCode <> OpCodes.Ldarg_0 then failwith "Expected allocation size"
    request.Previous.OpCode <- OpCodes.Ldc_I4_1
    ops.Insert(ops.IndexOf(request), Instruction.Create(OpCodes.Conv_U)))
mutate "NativeLimit" native "Allocate" (replace OpCodes.Bgt_Un_S OpCodes.Blt_Un_S)
mutate "ResizeLimit" native "ReallocateBlock" (replace OpCodes.Bgt_Un_S OpCodes.Blt_Un_S)
mutate "OomHook" exports "ThrowOutOfMemoryIfCaught" (replace OpCodes.Beq_S OpCodes.Bne_Un_S)
mutate "OomReserve" "System.Runtime.CatchFrames" "Run" (fun ops ->
    let request = ops |> Seq.pick (fun i ->
        match i.Operand with
        | :? GenericInstanceMethod as m when m.Name = "Of" -> Some m
        | _ -> None)
    if request.GenericArguments[0].FullName <> "System.OutOfMemoryException" then failwith "Expected OOM reserve"
    request.GenericArguments[0] <- request.Module.GetType("System.IndexOutOfRangeException"))
mutate "CopyOrder" native "Copy" (fun ops ->
    let dest = first OpCodes.Ldarg_1 ops
    let source = first OpCodes.Ldarg_0 ops
    dest.OpCode <- OpCodes.Ldarg_0
    source.OpCode <- OpCodes.Ldarg_1)
mutate "CopyCount" native "Copy" (fun ops ->
    let count = first OpCodes.Ldarg_2 ops
    count.OpCode <- OpCodes.Ldc_I4_0
    let il = ops |> Seq.find (fun i -> i.OpCode = OpCodes.Call)
    ops.Insert(ops.IndexOf(il), Instruction.Create(OpCodes.Conv_U)))

// Preserve the references from GraphCopy but change the helpers they call.
let layout name = mutate name "Internal.Runtime.MethodTable" name
layout "get_HasPointers" (fun ops ->
    ops.Clear()
    ops.Add(Instruction.Create(OpCodes.Ldc_I4_0))
    ops.Add(Instruction.Create(OpCodes.Ret)))
layout "get_RequiresAlign8" (replace OpCodes.And OpCodes.Or)
layout "get_IsParameterized" (replace OpCodes.And OpCodes.Or)
layout "get_ElementTypeKind" (replace OpCodes.Shr_Un OpCodes.Shl)
layout "get_IsValueType" (replace OpCodes.Blt_Un_S OpCodes.Bgt_Un_S)
layout "get_BaseType" (replace OpCodes.Brtrue_S OpCodes.Brfalse_S)
layout "get_Start" (fun ops ->
    let ret = first OpCodes.Ret ops
    ops.Insert(ops.IndexOf(ret), Instruction.Create(OpCodes.Ldc_I4_1))
    ops.Insert(ops.IndexOf(ret), Instruction.Create(OpCodes.Add)))
layout "get_GCSeriesCount" (replace OpCodes.Ldc_I4_M1 OpCodes.Ldc_I4_1)
layout "GCSeriesSize" (replace OpCodes.Sub OpCodes.Add)
layout "GCSeriesOffset" (replace OpCodes.Ldc_I4_2 OpCodes.Ldc_I4_1)
layout "GCPatternPointers" (replace OpCodes.Ldind_U2 OpCodes.Ldind_I2)
layout "GCPatternSkip" (replace OpCodes.Ldind_U4 OpCodes.Ldind_U2)
