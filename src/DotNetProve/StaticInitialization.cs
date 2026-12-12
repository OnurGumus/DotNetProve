using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // Accept one straight-line initializer: load literals or defaults,
    // construct a plain object, store it in the type's readonly field, return.
    // This says nothing about the object's identity or field values.
    bool OnlySentinel(Module m, TypeDefinitionHandle owner)
    {
        var ctor = m.R.GetTypeDefinition(owner).GetMethods()
            .FirstOrDefault(h => m.R.StringComparer.Equals(m.R.GetMethodDefinition(h).Name, ".cctor"));
        if (ctor.IsNil) return false;
        var md = m.R.GetMethodDefinition(ctor);
        if (md.RelativeVirtualAddress == 0) return false;
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0) return false;
        var il = body.GetILReader();
        int args = 0;
        try
        {
            while (il.RemainingBytes > 0)
            {
                var op = (ILOpCode)il.ReadByte();
                switch (op)
                {
                    case ILOpCode.Nop:
                        continue;
                    case >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4:
                        il.Offset += OperandSize(op);
                        // A small long or ulong can be an int literal
                        // followed by one non-throwing widening conversion.
                        var next = il;
                        if (next.RemainingBytes > 0 && (ILOpCode)next.ReadByte() is ILOpCode.Conv_i8 or ILOpCode.Conv_u8)
                            il = next;
                        break;
                    case ILOpCode.Ldnull or ILOpCode.Ldstr or ILOpCode.Ldc_i8 or ILOpCode.Ldc_r4 or ILOpCode.Ldc_r8:
                        il.Offset += OperandSize(op);
                        break;
                    case ILOpCode.Ldloca_s:
                        // C# passes a default struct (e.g. ulong?) by
                        // zeroing a local and immediately loading it.
                        int local = il.ReadByte();
                        if (body.LocalSignature.IsNil || il.ReadByte() != 0xfe || (0xfe00 | il.ReadByte()) != (int)ILOpCode.Initobj)
                            return false;
                        var locals = m.R.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(new TypeText(m), null);
                        if (local >= locals.Length || locals[local] != m.TypeName(MetadataTokens.EntityHandle(il.ReadInt32()))
                            || !SentinelValueType(locals[local]))
                            return false;
                        var load = (ILOpCode)il.ReadByte();
                        if (local < 4 ? (int)load != (int)ILOpCode.Ldloc_0 + local : load != ILOpCode.Ldloc_s || il.ReadByte() != local)
                            return false;
                        break;
                    case ILOpCode.Newobj:
                        var callee = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
                        if (args != callee.Sig.ParameterTypes.Length || !PlainSentinelCtor(m, callee)
                            || il.ReadByte() != (int)ILOpCode.Stsfld)
                            return false;
                        var token = MetadataTokens.EntityHandle(il.ReadInt32());
                        if (token.Kind != HandleKind.FieldDefinition) return false;
                        var field = m.R.GetFieldDefinition((FieldDefinitionHandle)token);
                        const FieldAttributes required = FieldAttributes.Static | FieldAttributes.InitOnly;
                        return field.GetDeclaringType() == owner && (field.Attributes & required) == required
                            && !m.Has(field.GetCustomAttributes(), "System.ThreadStaticAttribute")
                            && il.RemainingBytes == 1 && il.ReadByte() == (int)ILOpCode.Ret;
                    default:
                        return false;
                }
                args++;
            }
        }
        catch (Unsupported) { }
        catch (BadImageFormatException) { }
        return false;
    }

    // An embedded value type must itself have a supported layout.
    // Nullable<T> only needs the layout of T here: we never read it.
    bool SentinelValueType(string type)
    {
        const string nullable = "System.Nullable`1<";
        if (type.StartsWith(nullable, StringComparison.Ordinal) && type.EndsWith('>'))
            type = type[nullable.Length..^1];
        return TrySlotOf(type) is { Kind: 's' };
    }

    bool SentinelFields(Module m, TypeDefinition td)
    {
        foreach (var h in td.GetFields())
        {
            var field = m.R.GetFieldDefinition(h);
            if ((field.Attributes & FieldAttributes.Static) != 0) continue;
            // Reference fields hold only a pointer. A struct's contents
            // are part of the class layout even if its constructor is empty.
            var sig = m.R.GetBlobReader(field.Signature);
            sig.ReadSignatureHeader();
            byte kind = sig.ReadByte();
            if (kind is (byte)SignatureTypeCode.RequiredModifier or (byte)SignatureTypeCode.OptionalModifier)
                return false;
            if (kind == (byte)SignatureTypeCode.GenericTypeInstance) kind = sig.ReadByte();
            if (kind == (byte)SignatureTypeKind.ValueType && !SentinelValueType(field.DecodeSignature(new TypeText(m), null)))
                return false;
        }
        return true;
    }

    // Object itself or a local class like Val whose constructor only
    // copies arguments into this and calls the framework Object constructor.
    bool PlainSentinelCtor(Module m, Callee callee)
    {
        bool ObjectCtor(Callee c)
        {
            if (c.Key != "System.Object::.ctor()Void") return false;
            RequireFrameworkMember(c);
            return true;
        }

        if (ObjectCtor(callee)) return true;
        if (callee.Def is not { } ctor || ctor.M != m || callee.LocalOwner != m
            || callee.TypeArgs.Length != 0 || !IsCtor(ctor))
            return false;
        var md = m.R.GetMethodDefinition(ctor.H);
        var owner = md.GetDeclaringType();
        var td = m.R.GetTypeDefinition(owner);
        if (md.RelativeVirtualAddress == 0 || td.BaseType.IsNil || m.TypeName(td.BaseType) != "System.Object"
            // Explicit layouts can fail to load before the constructor
            // runs, for example when a reference overlaps an integer.
            || (td.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout
            || (td.Attributes & TypeAttributes.Abstract) != 0 || !SentinelFields(m, td)
            || InvariantOf(m.TypeName(owner)) != null
            || td.GetMethods().Any(h => m.R.GetString(m.R.GetMethodDefinition(h).Name) is ".cctor" or "Finalize"))
            return false;
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0) return false;
        var il = body.GetILReader();
        bool calledBase = false;
        while (il.RemainingBytes > 0)
        {
            var op = (ILOpCode)il.ReadByte();
            if (op == ILOpCode.Nop) continue;
            if (op == ILOpCode.Ret) return calledBase && il.RemainingBytes == 0;
            if (op != ILOpCode.Ldarg_0) return false;
            var next = (ILOpCode)il.ReadByte();
            if (next == ILOpCode.Call)
            {
                if (calledBase || !ObjectCtor(world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()))))
                    return false;
                calledBase = true;
                continue;
            }
            int arg = next switch
            {
                >= ILOpCode.Ldarg_1 and <= ILOpCode.Ldarg_3 => next - ILOpCode.Ldarg_0,
                ILOpCode.Ldarg_s => il.ReadByte(),
                _ => 0,
            };
            if (arg == 0 || arg > callee.Sig.ParameterTypes.Length || il.ReadByte() != (int)ILOpCode.Stfld)
                return false;
            var token = MetadataTokens.EntityHandle(il.ReadInt32());
            if (token.Kind != HandleKind.FieldDefinition) return false;
            var field = m.R.GetFieldDefinition((FieldDefinitionHandle)token);
            if (field.GetDeclaringType() != owner || (field.Attributes & FieldAttributes.Static) != 0)
                return false;
        }
        return false;
    }
}
