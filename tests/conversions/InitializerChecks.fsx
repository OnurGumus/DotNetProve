// The runtime checks the field's data flag as well as its RVA. Exercise
// inconsistent metadata and a length mismatch only on temporary test copies.
open System
open System.IO
open System.Reflection
open System.Reflection.Metadata
open System.Reflection.Metadata.Ecma335
open System.Reflection.PortableExecutable

let fixtures (source: string) (output: string) =
    let bytes = File.ReadAllBytes(source)
    use stream = new MemoryStream(bytes, false)
    use pe = new PEReader(stream)
    let md = pe.GetMetadataReader()
    let spec =
        md.MethodDefinitions
        |> Seq.map md.GetMethodDefinition
        |> Seq.filter (fun m -> md.GetString(m.Name) = "ConstantPredicateStops")
        |> Seq.exactlyOne
    let il: byte[] = pe.GetMethodBody(spec.RelativeVirtualAddress).GetILBytes()
    if il[0] <> byte ILOpCode.Ldc_i4_3 || il[1] <> byte ILOpCode.Newarr ||
       il[6] <> byte ILOpCode.Dup || il[7] <> byte ILOpCode.Ldtoken then
        failwith "Expected a three-element array initializer"
    let token = BitConverter.ToInt32(il, 8)
    let row = token &&& 0x00ffffff
    let field = md.GetFieldDefinition(MetadataTokens.FieldDefinitionHandle(row))
    if not (field.Attributes.HasFlag(FieldAttributes.HasFieldRVA)) || field.GetRelativeVirtualAddress() = 0 then
        failwith "Expected an initialized data field"
    let flags = pe.PEHeaders.MetadataStartOffset + md.GetTableMetadataOffset(TableIndex.Field)
                + (row - 1) * md.GetTableRowSize(TableIndex.Field)
    let missing = Array.copy bytes
    let attrs = uint16 (field.Attributes &&& ~~~FieldAttributes.HasFieldRVA)
    BitConverter.GetBytes(attrs).CopyTo(missing, flags)
    File.WriteAllBytes(Path.Combine(output, "missing-flag.dll"), missing)

    let start = bytes.AsSpan().IndexOf(il.AsSpan())
    if start < 0 || bytes.AsSpan().LastIndexOf(il.AsSpan()) <> start then
        failwith "Cannot uniquely locate the array initializer"
    let longer = Array.copy bytes
    longer[start] <- byte ILOpCode.Ldc_i4_4
    File.WriteAllBytes(Path.Combine(output, "wrong-length.dll"), longer)

fixtures fsi.CommandLineArgs[1] fsi.CommandLineArgs[2]
