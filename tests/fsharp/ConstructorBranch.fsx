// F# source cannot branch into the compiler's argument stores. Change
// the first short comparison in a copy of Window's constructor to do so.
open System
open System.IO
open System.Reflection.Metadata
open System.Reflection.PortableExecutable

let patch (source: string) (destination: string) =
    let bytes = File.ReadAllBytes(source)
    use stream = new MemoryStream(bytes, false)
    use pe = new PEReader(stream)
    let md = pe.GetMetadataReader()
    let window =
        md.TypeDefinitions
        |> Seq.map md.GetTypeDefinition
        |> Seq.find (fun t -> md.GetString(t.Name) = "Window" && not (t.GetDeclaringType().IsNil) &&
                              md.GetString(md.GetTypeDefinition(t.GetDeclaringType()).Name) = "Accounts")
    let ctor =
        window.GetMethods()
        |> Seq.map md.GetMethodDefinition
        |> Seq.filter (fun m -> md.GetString(m.Name) = ".ctor")
        |> Seq.exactlyOne
    let il: byte[] = pe.GetMethodBody(ctor.RelativeVirtualAddress).GetILBytes()
    let start = bytes.AsSpan().IndexOf(il.AsSpan())
    if start < 0 || bytes.AsSpan().LastIndexOf(il.AsSpan()) <> start then
        failwith "Cannot uniquely locate the constructor body"
    let copy = il.AsSpan().IndexOf([| byte ILOpCode.Ldarg_0; byte ILOpCode.Ldarg_1; byte ILOpCode.Stfld |].AsSpan())
    let branch =
        [0 .. il.Length - 14]
        |> List.find (fun i ->
            il[i] = byte ILOpCode.Ldarg_0 && il[i+1] = byte ILOpCode.Ldfld &&
            il[i+6] = byte ILOpCode.Ldarg_0 && il[i+7] = byte ILOpCode.Ldfld &&
            il[i+12] = byte ILOpCode.Bgt_s)
        |> (+) 12
    let delta = copy - (branch + 2)
    if copy < 0 || delta >= 0 || delta < -128 then failwith "Missing short branch target"
    bytes[start + branch + 1] <- byte delta
    File.WriteAllBytes(destination, bytes)

patch fsi.CommandLineArgs[1] fsi.CommandLineArgs[2]
