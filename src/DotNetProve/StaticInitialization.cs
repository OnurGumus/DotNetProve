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
        var td = m.R.GetTypeDefinition(owner);
        var ctor = td.GetMethods()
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
            if (!SentinelLayout(m, td)) return false;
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

    // The prover packs fields without padding or declared sizes. That
    // model cannot establish that the CLR can load an arbitrary struct.
    // Restrict embedded values to scalars, enums and their nullable forms.
    bool SentinelValueType(string type)
    {
        const string nullable = "System.Nullable`1<";
        if (type.StartsWith(nullable, StringComparison.Ordinal) && type.EndsWith('>'))
            type = type[nullable.Length..^1];
        CheckElementName(type); // A user-defined struct can have a primitive's short name.
        return PrimitiveRules.Scalar(type)
            || world.Enums.ContainsKey(type) && world.Types.GetValueOrDefault(type) is not null;
    }

    static bool PlainClassLayout(TypeDefinition td) =>
        !td.BaseType.IsNil && td.GetGenericParameters().Count == 0 && td.GetLayout().IsDefault
        && (td.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.AutoLayout;

    // Both the owner and the allocated class must load. Static fields
    // can require the loader to lay out a value type too.
    bool SentinelLayout(Module m, TypeDefinition td)
    {
        if (!PlainClassLayout(td) || m.TypeName(td.BaseType) != "System.Object")
            return false;
        foreach (var h in td.GetFields())
        {
            var field = m.R.GetFieldDefinition(h);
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

    bool ObjectCtor(Callee c)
    {
        if (c.Key != "System.Object::.ctor()Void") return false;
        RequireFrameworkMember(c);
        return true;
    }

    // Object itself or a local class like Val whose constructor only
    // copies arguments into this and calls the framework Object constructor.
    bool PlainSentinelCtor(Module m, Callee callee, Dictionary<int, int>? copies = null)
    {
        if (ObjectCtor(callee)) return true;
        if (callee.Def is not { } ctor || ctor.M != m || callee.LocalOwner != m
            || callee.TypeArgs.Length != 0 || !IsCtor(ctor))
            return false;
        var md = m.R.GetMethodDefinition(ctor.H);
        var owner = md.GetDeclaringType();
        var td = m.R.GetTypeDefinition(owner);
        if (md.RelativeVirtualAddress == 0 || (td.Attributes & TypeAttributes.Abstract) != 0 || !SentinelLayout(m, td)
            || InvariantOf(m.TypeName(owner)) != null
            || td.GetMethods().Any(h => m.R.GetString(m.R.GetMethodDefinition(h).Name) is ".cctor" or "Finalize"))
            return false;
        return CopiesArguments(ctor, callee.Sig.ParameterTypes.Length, valueType: false, links: copies);
    }

    // Used for both static sentinels and read-only fold steps. A struct
    // writes its own fields without invoking the Object constructor.
    bool CopiesArguments(MethodRef ctor, int parameters, bool valueType, Dictionary<string, int>? copies = null, string? unionBase = null,
        Dictionary<int, int>? links = null)
    {
        var m = ctor.M;
        var md = m.R.GetMethodDefinition(ctor.H);
        var owner = md.GetDeclaringType();
        if (md.RelativeVirtualAddress == 0) return false;
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0) return false;
        var il = body.GetILReader();
        bool calledBase = valueType;
        while (il.RemainingBytes > 0)
        {
            var op = (ILOpCode)il.ReadByte();
            if (op == ILOpCode.Nop) continue;
            if (op == ILOpCode.Ret) return calledBase && il.RemainingBytes == 0;
            if (op != ILOpCode.Ldarg_0) return false;
            var next = (ILOpCode)il.ReadByte();
            if (next == ILOpCode.Call)
            {
                var parent = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
                if (calledBase || (unionBase == null ? !ObjectCtor(parent)
                    : parent.Key != unionBase + "::.ctor()Void" || parent.Def == null || !CopiesArguments(parent.Def, 0, false)))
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
            if (arg == 0 || arg > parameters || il.ReadByte() != (int)ILOpCode.Stfld)
                return false;
            var token = MetadataTokens.EntityHandle(il.ReadInt32());
            if (token.Kind != HandleKind.FieldDefinition) return false;
            var field = m.R.GetFieldDefinition((FieldDefinitionHandle)token);
            if (copies != null && !copies.TryAdd(m.R.GetString(field.Name), arg)) return false;
            if (field.GetDeclaringType() != owner || (field.Attributes & FieldAttributes.Static) != 0)
                return false;
            // The final assignment to a field determines its outgoing link.
            if (links != null) links[MetadataTokens.GetToken(token)] = arg - 1;
        }
        return false;
    }
}
