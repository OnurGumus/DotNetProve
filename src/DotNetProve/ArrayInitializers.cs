using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Text;

sealed partial class Proof
{
    // Recognize only newarr; dup; ldtoken field; call InitializeArray.
    // NewArray has already checked allocation and created fresh mutable
    // storage. No general field handle or arbitrary call is modeled here.
    void InitializeArrayData(Module m, Frame f, State st, int pc, EntityHandle element, Val array, ref BlobReader rest)
    {
        var r = rest;
        if (r.RemainingBytes < 11 || r.ReadByte() != (byte)ILOpCode.Dup || r.ReadByte() != (byte)ILOpCode.Ldtoken)
            return;
        int fieldToken = r.ReadInt32();
        if (fieldToken >> 24 != (int)TableIndex.Field || r.ReadByte() != (byte)ILOpCode.Call)
            return;
        int callToken = r.ReadInt32();
        if (callToken >> 24 != (int)TableIndex.MemberRef) return;
        try
        {
            var field = (FieldDefinitionHandle)MetadataTokens.EntityHandle(fieldToken);
            var call = (MemberReferenceHandle)MetadataTokens.EntityHandle(callToken);
            var member = m.R.GetMemberReference(call);
            if (m.R.GetString(member.Name) != "InitializeArray") return;
            if (UsesZeroCore() || !FrameworkType(m, member.Parent, "System.Runtime.CompilerServices.RuntimeHelpers")
                || !InitializerSignature(m, member))
                throw new Unsupported("an unrecognized RuntimeHelpers.InitializeArray");
            RequireFrameworkMember(world.Resolve(m, call));
            int end = r.Offset;
            if (BranchTargets(f.Il).Any(at => at > pc && at < end))
                throw new Unsupported("a branch into an array initializer");
            CopyArrayData(m, st, element, array, field);
            rest.Offset = end;
        }
        catch (BadImageFormatException)
        {
            throw new Unsupported("invalid array initializer metadata");
        }
    }

    void CopyArrayData(Module m, State st, EntityHandle element, Val array, FieldDefinitionHandle field)
    {
        string type = m.TypeName(element);
        if (!FrameworkType(m, element, type) || type is not ("System.Boolean" or "System.Byte" or "System.SByte"
            or "System.Char" or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32"
            or "System.Int64" or "System.UInt64" or "System.Single" or "System.Double"))
            throw new Unsupported("an array initializer for " + type);
        var span = array.Span ?? throw new Unsupported("missing array storage");
        if (span.Length.K is not ulong count || count > int.MaxValue)
            throw new Unsupported("a variable length array initializer");
        var fd = m.R.GetFieldDefinition(field);
        // The table can still contain a row when the runtime considers the
        // field invalid. Check the field itself before consulting that row.
        const FieldAttributes data = FieldAttributes.Assembly | FieldAttributes.Static | FieldAttributes.HasFieldRVA;
        if (fd.Attributes != (data | FieldAttributes.InitOnly) && !(m.IsFSharp && fd.Attributes == data))
            throw new Unsupported("invalid array initializer field");
        int size = DataFieldSize(m, fd);
        if (size <= 0)
            throw new Unsupported("invalid array initializer storage type");
        if (MemoryRanges.ByteOffset((uint)count, span.ElemBytes) != (ulong)size)
            throw new Unsupported("an array initializer with a different storage size");
        CheckArrayDataFields(m);
        int rva = fd.GetRelativeVirtualAddress();
        int index = rva <= 0 ? -1 : m.Pe.PEHeaders.GetContainingSectionIndex(rva);
        if (index < 0)
            throw new Unsupported("an array initializer outside the image");
        var section = m.Pe.PEHeaders.SectionHeaders[index];
        var block = m.Pe.GetSectionData(rva);
        if (size > block.Length || section.SizeOfRawData < 0
            || !MemoryRanges.FitsRegion((ulong)((long)rva - section.VirtualAddress), (ulong)size, (ulong)section.SizeOfRawData))
            throw new Unsupported("truncated array initializer data");
        var bytes = block.GetContent(0, size);
        if (type == "System.Boolean" && bytes.Any(b => b > 1))
            throw new Unsupported("noncanonical Boolean array data");

        // The memory model uses byte addresses in little-endian order.
        // A balanced lookup keeps the SMT term depth logarithmic.
        var body = new StringBuilder();
        void Bytes(int start, int length)
        {
            if (length == 1)
            {
                body.Append($"(_ bv{bytes[start]} 8)");
                return;
            }
            int mid = length / 2;
            body.Append($"(ite (bvult a (_ bv{start + mid} 64)) ");
            Bytes(start, mid);
            body.Append(' ');
            Bytes(start + mid, length - mid);
            body.Append(')');
        }
        body.Append($"(ite (bvult a (_ bv{size} 64)) ");
        Bytes(0, size);
        body.Append(" #x00)");
        st.Mem = st.Mem.SetItem(span.Mem, _s.MemFn(body.ToString()));
    }

    bool FrameworkType(Module m, EntityHandle h, string name)
    {
        if (h.Kind != HandleKind.TypeReference || m.TypeName(h) != name || world.AmbiguousStorage.Contains(name))
            return false;
        var scope = m.R.GetTypeReference((TypeReferenceHandle)h).ResolutionScope;
        if (scope.Kind != HandleKind.AssemblyReference) return false;
        var a = m.R.GetAssemblyReference((AssemblyReferenceHandle)scope);
        return a.Culture.IsNil && World.FrameworkReference(m.R.GetString(a.Name),
            Convert.ToHexString(a.GetAssemblyName().GetPublicKeyToken() ?? []));
    }

    bool InitializerSignature(Module m, MemberReference member)
    {
        var sig = m.R.GetBlobReader(member.Signature);
        return sig.ReadSignatureHeader().RawValue == 0 && sig.ReadCompressedInteger() == 2
            && sig.ReadSignatureTypeCode() == SignatureTypeCode.Void
            && sig.ReadByte() == (byte)SignatureTypeKind.Class && FrameworkType(m, sig.ReadTypeHandle(), "System.Array")
            && sig.ReadByte() == (byte)SignatureTypeKind.ValueType && FrameworkType(m, sig.ReadTypeHandle(), "System.RuntimeFieldHandle")
            && sig.RemainingBytes == 0;
    }

    // A compiler may use an integer field for a small blob or a local,
    // fieldless explicit-layout value type. Never infer size from its name.
    int DataFieldSize(Module m, FieldDefinition field)
    {
        var sig = m.R.GetBlobReader(field.Signature);
        if (sig.ReadSignatureHeader().RawValue != (byte)SignatureKind.Field) return 0;
        byte code = sig.ReadByte();
        if (code != (byte)SignatureTypeKind.ValueType)
            return sig.RemainingBytes == 0 ? (SignatureTypeCode)code switch
            {
                SignatureTypeCode.Int16 => 2,
                SignatureTypeCode.Int32 => 4,
                SignatureTypeCode.Int64 => 8,
                _ => 0
            } : 0;
        var type = sig.ReadTypeHandle();
        if (type.Kind != HandleKind.TypeDefinition || sig.RemainingBytes != 0) return 0;
        var td = m.R.GetTypeDefinition((TypeDefinitionHandle)type);
        // Both compilers emit a plain nested type alongside the field.
        // Attributes such as InlineArray and IsByRefLike change whether
        // the runtime can use the type for static storage.
        const TypeAttributes storage = TypeAttributes.NestedAssembly | TypeAttributes.ExplicitLayout | TypeAttributes.Sealed;
        if ((td.Attributes & ~TypeAttributes.BeforeFieldInit) != storage
            || td.GetDeclaringType() != field.GetDeclaringType() || td.GetCustomAttributes().Count != 0
            || td.GetInterfaceImplementations().Count != 0 || td.GetMethodImplementations().Count != 0
            || td.GetFields().Count != 0 || td.GetMethods().Count != 0 || td.GetGenericParameters().Count != 0
            || !FrameworkType(m, td.BaseType, "System.ValueType")) return 0;
        // The CLR checks packing even for a fieldless explicit-layout type.
        var layout = td.GetLayout();
        return layout.PackingSize is 0 or 1 or 2 or 4 or 8 or 16 or 32 or 64 or 128 ? layout.Size : 0;
    }

    // F# emits internal fields without initonly. Exclude writes, including
    // writes through another RVA field that could alias the same bytes.
    readonly HashSet<Module> _checkedArrayData = new();
    void CheckArrayDataFields(Module m)
    {
        if (_checkedArrayData.Contains(m)) return;
        foreach (var h in m.R.FieldDefinitions)
        {
            var fd = m.R.GetFieldDefinition(h);
            if ((fd.Attributes & FieldAttributes.HasFieldRVA) == 0) continue;
            var owner = m.R.GetTypeDefinition(fd.GetDeclaringType());
            if (owner.GetGenericParameters().Count != 0
                || (fd.Attributes & (FieldAttributes.Static | FieldAttributes.Literal)) != FieldAttributes.Static
                || (fd.Attributes & FieldAttributes.InitOnly) == 0 && SettableOutside(m, fd)
                || world.StoredStatics.Contains(FieldName(m, MetadataTokens.GetToken(h)))
                || owner.GetMethods().Any(mh => m.R.GetString(m.R.GetMethodDefinition(mh).Name) == ".cctor"))
                throw new Unsupported("potentially writable array initializer data");
        }
        _checkedArrayData.Add(m);
    }
}
