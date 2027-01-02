using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Text;

sealed partial class Proof
{
    // Roslyn emits ldsflda, a constant length and the pointer constructor
    // for byte spans. No writable address is placed on the symbolic stack.
    static bool LiteralSpanConstructor(Module m, ref BlobReader r, out int length)
        => SpanConstructor(m, ref r, out length, out var type) &&
            type is "System.ReadOnlySpan`1<Byte>" or "System.ReadOnlySpan`1<SByte>";

    static bool SpanConstructor(Module m, ref BlobReader r, out int length, out string spanType)
    {
        length = -1;
        spanType = "";
        if (r.RemainingBytes < 6) return false;
        var op = (ILOpCode)r.ReadByte();
        length = op switch
        {
            >= ILOpCode.Ldc_i4_0 and <= ILOpCode.Ldc_i4_8 => InstructionStream.ImplicitInt((int)op),
            ILOpCode.Ldc_i4_s => r.ReadSByte(),
            ILOpCode.Ldc_i4 => r.ReadInt32(),
            _ => -1
        };
        if (length < 0 || r.RemainingBytes < 5 || r.ReadByte() != (byte)ILOpCode.Newobj ||
            MetadataTokens.EntityHandle(r.ReadInt32()) is not { Kind: HandleKind.MemberReference } token)
            return false;
        var ctor = m.R.GetMemberReference((MemberReferenceHandle)token);
        if (ctor.Parent.Kind != HandleKind.TypeSpecification || !m.R.StringComparer.Equals(ctor.Name, ".ctor")) return false;
        spanType = m.TypeName(ctor.Parent);
        var type = m.R.GetBlobReader(m.R.GetTypeSpecification((TypeSpecificationHandle)ctor.Parent).Signature);
        if (type.ReadSignatureTypeCode() != SignatureTypeCode.GenericTypeInstance ||
            type.ReadSignatureTypeCode() != SignatureTypeCode.TypeHandle ||
            !FrameworkTypeReference(m, type.ReadTypeHandle(), "System.Runtime")) return false;
        var sig = ctor.DecodeMethodSignature(new TypeText(m), null);
        return sig.Header.IsInstance && sig.ParameterTypes is ["Void*", "Int32"] && sig.ReturnType == "Void";
    }

    Val StackSpan(Module m, Frame f, State st, int pc, Val bytes, ref BlobReader rest)
    {
        // Consume both instructions together. No pointer or alias to the
        // allocation is available before the span has been constructed.
        var r = rest;
        if (UsesZeroCore() || !SpanConstructor(m, ref r, out int length, out string span) ||
            !span.StartsWith("System.Span`1<", StringComparison.Ordinal) || !span.EndsWith('>'))
            throw new Unsupported("localloc without a fixed-size Span constructor");
        string element = span["System.Span`1<".Length..^1];
        int stride = PrimitiveRules.FixedBytes(element);
        if (stride == 0 || bytes.K is not (> 0 and <= 4096 and var size) || size != (ulong)length * (ulong)stride)
            throw new Unsupported("stackalloc needs a matching constant size of 1 to 4096 bytes");
        CheckElementName(element);
        int end = r.Offset;
        if (BranchTargets(f.Il).Any(at => at > pc && at < end))
            throw new Unsupported("a branch into a stackalloc initializer");
        var body = m.Pe.GetMethodBody(m.R.GetMethodDefinition(f.Method.H).RelativeVirtualAddress);
        int region = _regions.Count;
        _regions.Add(new($"stackalloc at {Where(f.Method, pc)}", Smt.Const(size, 64)));
        st.Mem = st.Mem.SetItem(region, body.LocalVariablesInitialized ? ZeroMem() : _s.FreshMem($"stack{region}_mem"));
        rest = r;
        return new("span", 0, null, Span: new(region, Smt.Const(0, 64), Smt.Const((ulong)length, 32), stride));
    }

    readonly Dictionary<(Module, FieldDefinitionHandle), int> _spanData = new();

    Val? LiteralSpan(Module m, Frame f, int pc, int token, bool address, ref BlobReader rest)
    {
        if (UsesZeroCore() || MetadataTokens.EntityHandle(token) is not { Kind: HandleKind.FieldDefinition } h)
            return null;
        var field = (FieldDefinitionHandle)h;
        var fd = m.R.GetFieldDefinition(field);
        if ((fd.Attributes & FieldAttributes.HasFieldRVA) == 0) return null;
        if (!InitializerRules.DataField((int)fd.Attributes, false) || DataFieldSize(m, fd) is not (> 0 and var size))
            throw new Unsupported("invalid constant span field");
        var r = rest;
        int length, stride = 1;
        if (address)
        {
            if (!LiteralSpanConstructor(m, ref r, out length) || length > size)
                throw new Unsupported("an escaping static data address");
        }
        else
        {
            if (r.RemainingBytes < 5 || r.ReadByte() != (byte)ILOpCode.Call) return null;
            var target = MetadataTokens.EntityHandle(r.ReadInt32());
            if (!FrameworkStaticMember(m, target, "System.Runtime.CompilerServices.RuntimeHelpers", "CreateSpan", "System.Runtime"))
                return null;
            var call = world.Resolve(m, target);
            RequireFrameworkMember(call);
            if (call.HasThis || call.MethodArgs is not [var element] ||
                call.Sig.ParameterTypes is not ["System.RuntimeFieldHandle"] ||
                call.Sig.ReturnType != "System.ReadOnlySpan`1<!!0>" ||
                !PrimitiveRules.DecimalInteger(element, true))
                throw new Unsupported("unsupported RuntimeHelpers.CreateSpan signature");
            CheckElementName(element);
            stride = PrimitiveRules.FixedBytes(element);
            if (size % stride != 0 || fd.GetRelativeVirtualAddress() % stride != 0)
                throw new Unsupported("unaligned span initializer");
            length = size / stride;
        }
        int end = r.Offset;
        if (BranchTargets(f.Il).Any(at => at > pc && at < end))
            throw new Unsupported("a branch into a span initializer");
        if (!_spanData.TryGetValue((m, field), out int region))
        {
            string memory = InitializerMemory(m, field, size, false);
            region = _regions.Count;
            _regions.Add(new("constant span", Smt.Const((ulong)size, 64)));
            _constantMem[region] = memory;
            _spanData[(m, field)] = region;
        }
        rest.Offset = end;
        return new("span", 0, null, Span: new(region, Smt.Const(0, 64), Smt.Const((ulong)length, 32), stride));
    }

    // Recognize only newarr; dup; ldtoken field; call InitializeArray.
    // NewArray has already checked allocation and created fresh mutable
    // storage. No general field handle or arbitrary call is modeled here.
    void InitializeArrayData(Module m, Frame f, State st, int pc, EntityHandle element, Val array, ref BlobReader rest)
    {
        var r = rest;
        if (r.RemainingBytes < 11 || r.ReadByte() != (byte)ILOpCode.Dup || r.ReadByte() != (byte)ILOpCode.Ldtoken)
            return;
        int fieldToken = r.ReadInt32();
        if (r.ReadByte() != (byte)ILOpCode.Call)
            return;
        int callToken = r.ReadInt32();
        if (!ByteRanges.InitializerToken(fieldToken, callToken)) return;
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

    // Never infer an enum width from the RVA blob or its field type.
    bool KnownEnumStorage(string type)
    {
        if (world.AmbiguousStorage.Contains(type) || !world.Enums.TryGetValue(type, out var storage)
            || storage is not ("Byte" or "SByte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64")
            || world.Types.GetValueOrDefault(type) is not { } definition) return false;
        var (module, handle) = definition;
        var td = module.R.GetTypeDefinition(handle);
        if (!FrameworkType(module, td.BaseType, "System.Enum")) return false;
        var fields = td.GetFields().Select(h => module.R.GetFieldDefinition(h))
            .Where(f => (f.Attributes & FieldAttributes.Static) == 0).ToArray();
        if (fields.Length != 1 || !module.R.StringComparer.Equals(fields[0].Name, "value__")) return false;
        var sig = module.R.GetBlobReader(fields[0].Signature);
        return sig.ReadByte() == (byte)SignatureKind.Field && sig.ReadSignatureTypeCode() is
            (SignatureTypeCode.Byte or SignatureTypeCode.SByte or SignatureTypeCode.Int16 or SignatureTypeCode.UInt16
            or SignatureTypeCode.Int32 or SignatureTypeCode.UInt32 or SignatureTypeCode.Int64 or SignatureTypeCode.UInt64)
            && sig.RemainingBytes == 0;
    }

    void CopyArrayData(Module m, State st, EntityHandle element, Val array, FieldDefinitionHandle field)
    {
        string type = m.TypeName(element);
        bool primitive = FrameworkType(m, element, type) && type is ("System.Boolean" or "System.Byte" or "System.SByte"
            or "System.Char" or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32"
            or "System.Int64" or "System.UInt64" or "System.Single" or "System.Double");
        if (!primitive && !KnownEnumStorage(type))
            throw new Unsupported("an array initializer for " + type);
        var span = array.Span ?? throw new Unsupported("missing array storage");
        if (span.Length.K is not ulong count || count > int.MaxValue)
            throw new Unsupported("a variable length array initializer");
        var fd = m.R.GetFieldDefinition(field);
        // The table can still contain a row when the runtime considers the
        // field invalid. Check the field itself before consulting that row.
        if (!InitializerRules.DataField((int)fd.Attributes, m.IsFSharp))
            throw new Unsupported("invalid array initializer field");
        int size = DataFieldSize(m, fd);
        if (size <= 0)
            throw new Unsupported("invalid array initializer storage type");
        if (!StorageLayout.CopyFits(count, span.ElemBytes, size))
            throw new Unsupported("an array initializer with a different storage size");
        st.Mem = st.Mem.SetItem(span.Mem, InitializerMemory(m, field, size, type == "System.Boolean"));
    }

    string InitializerMemory(Module m, FieldDefinitionHandle field, int size, bool boolean)
    {
        CheckArrayDataFields(m);
        var fd = m.R.GetFieldDefinition(field);
        int rva = fd.GetRelativeVirtualAddress();
        int index = rva <= 0 ? -1 : m.Pe.PEHeaders.GetContainingSectionIndex(rva);
        if (index < 0)
            throw new Unsupported("an array initializer outside the image");
        var section = m.Pe.PEHeaders.SectionHeaders[index];
        var block = m.Pe.GetSectionData(rva);
        if (!ByteRanges.CanRead(rva, section.VirtualAddress, section.SizeOfRawData, block.Length, size))
            throw new Unsupported("truncated array initializer data");
        var bytes = block.GetContent(0, size);
        if (boolean && bytes.Any(b => b > 1))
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
            int mid = ByteRanges.Middle(start, length);
            body.Append($"(ite (bvult a (_ bv{mid} 64)) ");
            Bytes(start, mid - start);
            body.Append(' ');
            Bytes(mid, ByteRanges.RightHalf(start, length));
            body.Append(')');
        }
        body.Append($"(ite (bvult a (_ bv{size} 64)) ");
        Bytes(0, size);
        body.Append(" #x00)");
        return _s.MemFn(body.ToString());
    }

    bool FrameworkType(Module m, EntityHandle h, string name)
    {
        if (h.Kind != HandleKind.TypeReference || m.TypeName(h) != name || world.AmbiguousStorage.Contains(name))
            return false;
        var scope = m.R.GetTypeReference((TypeReferenceHandle)h).ResolutionScope;
        if (scope.Kind != HandleKind.AssemblyReference) return false;
        var a = m.R.GetAssemblyReference((AssemblyReferenceHandle)scope);
        return a.Culture.IsNil && FrameworkReference(m.R.GetString(a.Name),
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
            return InitializerRules.IntegerBytes(code, sig.RemainingBytes);
        var type = sig.ReadTypeHandle();
        if (type.Kind != HandleKind.TypeDefinition || sig.RemainingBytes != 0) return 0;
        var td = m.R.GetTypeDefinition((TypeDefinitionHandle)type);
        // Both compilers emit a plain nested type alongside the field.
        // Attributes such as InlineArray and IsByRefLike change whether
        // the runtime can use the type for static storage.
        if (!ByteRanges.Blob((int)td.Attributes, td.GetDeclaringType() == field.GetDeclaringType(),
                td.GetCustomAttributes().Count, td.GetInterfaceImplementations().Count,
                td.GetMethodImplementations().Count, td.GetFields().Count, td.GetMethods().Count, td.GetGenericParameters().Count)
            || !FrameworkType(m, td.BaseType, "System.ValueType")) return 0;
        // The CLR checks packing even for a fieldless explicit-layout type.
        var layout = td.GetLayout();
        return InitializerRules.PackedSize(layout.PackingSize, layout.Size);
    }

    // F# emits internal fields without initonly. Exclude writes, including
    // writes through another RVA field that could alias the same bytes.
    readonly HashSet<Module> _checkedArrayData = new();
    void CheckArrayDataFields(Module m)
    {
        if (_checkedArrayData.Contains(m)) return;
        // ReadOnlySpan itself cannot write. If this module can discard
        // readonly through a byref helper, even an ordinary array copy may
        // share that blob. Refuse it until the alias can be excluded.
        bool exposesSpan = false;
        HashSet<EntityHandle> writable = [];
        foreach (var memberHandle in m.R.MemberReferences)
        {
            var member = m.R.GetMemberReference(memberHandle);
            if (member.GetKind() != MemberReferenceKind.Method) continue;
            string name = m.R.GetString(member.Name);
            if (name is not (".ctor" or "CreateSpan" or "GetReference" or "AsRef")) continue;
            string owner = m.TypeName(member.Parent);
            exposesSpan |= name == "CreateSpan" && owner == "System.Runtime.CompilerServices.RuntimeHelpers"
                || name == ".ctor" && owner.StartsWith("System.ReadOnlySpan`1<", StringComparison.Ordinal)
                && member.DecodeMethodSignature(new TypeText(m), null).ParameterTypes is ["Void*", "Int32"];
            if (name == "GetReference" && owner == "System.Runtime.InteropServices.MemoryMarshal"
                || name == "AsRef" && owner == "System.Runtime.CompilerServices.Unsafe") writable.Add(memberHandle);
        }
        if (exposesSpan && writable.Count != 0 && UsedOutsideBuffers(m, writable))
            throw new Unsupported("potentially writable array initializer data");
        foreach (var h in m.R.FieldDefinitions)
        {
            var fd = m.R.GetFieldDefinition(h);
            if ((fd.Attributes & FieldAttributes.HasFieldRVA) == 0) continue;
            var owner = m.R.GetTypeDefinition(fd.GetDeclaringType());
            if (!ByteRanges.StaticData((int)fd.Attributes, owner.GetGenericParameters().Count,
                    (fd.Attributes & FieldAttributes.InitOnly) == 0 && SettableOutside(m, fd))
                || world.StoredStatics.Contains(FieldName(m, MetadataTokens.GetToken(h)))
                || owner.GetMethods().Any(mh => m.R.GetString(m.R.GetMethodDefinition(mh).Name) == ".cctor"))
                throw new Unsupported("potentially writable array initializer data");
        }
        _checkedArrayData.Add(m);
    }
}
