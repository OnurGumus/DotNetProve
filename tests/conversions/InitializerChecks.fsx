// Exercise invalid field flags, storage types and lengths on temporary copies.
open System
open System.IO
open System.Reflection
open System.Reflection.Metadata
open System.Reflection.Metadata.Ecma335
open System.Reflection.PortableExecutable

let methodIL (pe: PEReader) (md: MetadataReader) (name: string) =
    let spec =
        md.MethodDefinitions
        |> Seq.map md.GetMethodDefinition
        |> Seq.filter (fun m -> md.GetString(m.Name) = name)
        |> Seq.exactlyOne
    pe.GetMethodBody(spec.RelativeVirtualAddress).GetILBytes()

let bodyOffset (bytes: byte[]) (il: byte[]) =
    let start = bytes.AsSpan().IndexOf(il.AsSpan())
    if start < 0 || bytes.AsSpan().LastIndexOf(il.AsSpan()) <> start then
        failwith "Cannot uniquely locate the array initializer"
    start

// ClassLayout and FieldRVA end with a simple index into TypeDef or Field.
let rowFor (pe: PEReader) (md: MetadataReader) (bytes: byte[]) table prefix parent =
    let start = pe.PEHeaders.MetadataStartOffset + md.GetTableMetadataOffset(table)
    let size = md.GetTableRowSize(table)
    let index offset =
        match size - prefix with
        | 2 -> int (BitConverter.ToUInt16(bytes, offset + prefix))
        | 4 -> BitConverter.ToInt32(bytes, offset + prefix)
        | _ -> failwith "Unexpected metadata index size"
    Seq.init (md.GetTableRowCount(table)) (fun i -> start + i * size)
    |> Seq.filter (fun offset -> index offset = parent)
    |> Seq.exactlyOne

let fixtures (source: string) (output: string) =
    let bytes = File.ReadAllBytes(source)
    use stream = new MemoryStream(bytes, false)
    use pe = new PEReader(stream)
    let md = pe.GetMetadataReader()
    let il = methodIL pe md "ConstantPredicateStops"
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

    let mutable signature = md.GetBlobReader(field.Signature)
    if signature.ReadSignatureHeader().Kind <> SignatureKind.Field ||
       signature.ReadByte() <> byte SignatureTypeKind.ValueType then
        failwith "Expected a value type for the initializer data"
    let storage = signature.ReadTypeHandle()
    if storage.Kind <> HandleKind.TypeDefinition then
        failwith "Expected a local storage type"
    let typeRow = MetadataTokens.GetRowNumber(storage)
    let td = md.GetTypeDefinition(MetadataTokens.TypeDefinitionHandle(typeRow))
    let typeFlags = pe.PEHeaders.MetadataStartOffset + md.GetTableMetadataOffset(TableIndex.TypeDef)
                    + (typeRow - 1) * md.GetTableRowSize(TableIndex.TypeDef)
    let invalid = Array.copy bytes
    BitConverter.GetBytes(uint32 (td.Attributes ||| TypeAttributes.Interface)).CopyTo(invalid, typeFlags)
    File.WriteAllBytes(Path.Combine(output, "interface-storage.dll"), invalid)

    // Retarget one attribute in each copy. Keep the CustomAttribute table
    // ordered by its parent index, as required by the metadata reader.
    let withAttribute sourceType name file =
        // Other ref structs in the assembly also carry IsByRefLikeAttribute.
        // Use only the attribute on the fixture declared in ConstantArrays.cs.
        let donor =
            md.TypeDefinitions
            |> Seq.map md.GetTypeDefinition
            |> Seq.filter (fun t -> t.Namespace.IsNil && md.GetString(t.Name) = sourceType)
            |> Seq.exactlyOne
        let attr =
            donor.GetCustomAttributes()
            |> Seq.filter (fun h ->
                let ctor = md.GetCustomAttribute(h).Constructor
                if ctor.Kind <> HandleKind.MemberReference then false else
                let parent = md.GetMemberReference(MemberReferenceHandle.op_Explicit(ctor)).Parent
                parent.Kind = HandleKind.TypeReference &&
                    md.GetString(md.GetTypeReference(TypeReferenceHandle.op_Explicit(parent)).Name) = name)
            |> Seq.exactlyOne
        let table = TableIndex.CustomAttribute
        let offset = pe.PEHeaders.MetadataStartOffset + md.GetTableMetadataOffset(table)
        let size = md.GetTableRowSize(table)
        if size <> 6 then failwith "Expected small CustomAttribute indices"
        let rows = Array.init (md.GetTableRowCount(table)) (fun i -> Array.sub bytes (offset + i * size) size)
        let parent = uint16 (CodedIndex.HasCustomAttribute(storage))
        BitConverter.GetBytes(parent).CopyTo(rows[MetadataTokens.GetRowNumber(attr) - 1], 0)
        let copy = Array.copy bytes
        rows |> Array.sortBy (fun row -> BitConverter.ToUInt16(row, 0))
             |> Array.iteri (fun i row -> row.CopyTo(copy, offset + i * size))
        File.WriteAllBytes(Path.Combine(output, file), copy)
    withAttribute "InlineStorage" "InlineArrayAttribute" "inline-storage.dll"
    withAttribute "ByRefStorage" "IsByRefLikeAttribute" "byref-storage.dll"

    let packing = rowFor pe md bytes TableIndex.ClassLayout 6 typeRow
    let badPacking = Array.copy bytes
    BitConverter.GetBytes(3us).CopyTo(badPacking, packing)
    File.WriteAllBytes(Path.Combine(output, "invalid-packing.dll"), badPacking)

    let start = bodyOffset bytes il
    let longer = Array.copy bytes
    longer[start] <- byte ILOpCode.Ldc_i4_4
    File.WriteAllBytes(Path.Combine(output, "wrong-length.dll"), longer)

    // The field still describes three Int32s, but only eleven bytes
    // remain in the section. The reader must reject the entire copy.
    let sectionIndex = pe.PEHeaders.GetContainingSectionIndex(field.GetRelativeVirtualAddress())
    let section = pe.PEHeaders.SectionHeaders[sectionIndex]
    let last = section.VirtualAddress + min section.VirtualSize section.SizeOfRawData
    let truncated = Array.copy bytes
    let fieldRva = rowFor pe md bytes TableIndex.FieldRva 4 row
    BitConverter.GetBytes(last - 11).CopyTo(truncated, fieldRva)
    File.WriteAllBytes(Path.Combine(output, "truncated-data.dll"), truncated)

// F# emits mutable data fields. In temporary copies, replace initializedBytes
// with a method that clears the integer data or a smaller field overlapping it.
let writers (source: string) (output: string) =
    let bytes = File.ReadAllBytes(source)
    use stream = new MemoryStream(bytes, false)
    use pe = new PEReader(stream)
    let md = pe.GetMetadataReader()
    let dataField (il: byte[]) =
        let pos = il.AsSpan().IndexOf([| byte ILOpCode.Dup; byte ILOpCode.Ldtoken |].AsSpan())
        if pos < 0 then failwith "Expected array data"
        let token = BitConverter.ToInt32(il, pos + 2)
        let field = md.GetFieldDefinition(MetadataTokens.FieldDefinitionHandle(token &&& 0xffffff))
        let mutable sigReader = md.GetBlobReader(field.Signature)
        if sigReader.ReadSignatureHeader().Kind <> SignatureKind.Field ||
           sigReader.ReadByte() <> byte SignatureTypeKind.ValueType then
            failwith "Expected an F# storage type"
        token, MetadataTokens.GetToken(sigReader.ReadTypeHandle()), field.GetRelativeVirtualAddress()
    let writer = methodIL pe md "initializedBytes"
    let start = bodyOffset bytes writer
    let direct, directType, rva = dataField (methodIL pe md "initializedIntegers")
    let alias, aliasType, other = dataField writer
    if rva = 0 || other = 0 || other = rva then failwith "Expected two separate fields"
    let write name (field: int) (storage: int) =
        let copy = Array.copy bytes
        if field = alias then
            let offset = rowFor pe md bytes TableIndex.FieldRva 4 (alias &&& 0xffffff)
            BitConverter.GetBytes(rva).CopyTo(copy, offset)
        let body = [| yield byte ILOpCode.Ldsflda; yield! BitConverter.GetBytes(field)
                      yield 0xfeuy; yield 0x15uy // initobj
                      yield! BitConverter.GetBytes(storage)
                      yield byte ILOpCode.Ldc_i4_0; yield byte ILOpCode.Ret |]
        Array.Clear(copy, start, writer.Length)
        body.CopyTo(copy, start + writer.Length - body.Length)
        File.WriteAllBytes(Path.Combine(output, name), copy)
    write "direct-writer.dll" direct directType
    write "alias-writer.dll" alias aliasType

let work = fsi.CommandLineArgs[1]
fixtures (Path.Combine(work, "conversions", "Specs.dll")) work
writers (Path.Combine(work, "fsharp", "Specs.dll")) work
