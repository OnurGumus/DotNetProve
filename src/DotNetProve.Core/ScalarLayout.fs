module DotNetProve.Core.ScalarLayout

open System
open System.Diagnostics.Contracts
open System.Reflection.Metadata
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// A pointer occupies one native word regardless of the pointee's name.
[<Pure; NoCompilerInlining>]
let Native (name: string) pointer =
    Contract.Ensures(not (Contract.Result<bool>()) = (not pointer && name <> "UIntPtr" && name <> "IntPtr"))
    match name with
    | "IntPtr" | "UIntPtr" -> true
    | _ -> pointer

[<Pure>]
let Size (name: string) systemDecimal pointer width =
    Contract.Requires(not (isNull name))
    Contract.Requires(width = 16 || width = 32 || width = 64)
    Contract.Ensures(Contract.Result<int>() =
        (if PrimitiveRules.FixedBytes name <> 0 then PrimitiveRules.FixedBytes name
         elif systemDecimal then 16
         elif Native name pointer then width / 8
         else 0))
    Contract.Ensures(Contract.Result<int>() = 0 || Contract.Result<int>() = 1 || Contract.Result<int>() = 2 ||
                     Contract.Result<int>() = 4 || Contract.Result<int>() = 8 || Contract.Result<int>() = 16)
    PrimitiveRules.StorageBytes (PrimitiveRules.FixedBytes name) systemDecimal (Native name pointer) width

[<Pure>]
let IntegerBits (name: string) native width =
    Contract.Requires(not (isNull name))
    Contract.Requires(width = 16 || width = 32 || width = 64)
    Contract.Ensures(int64 (Contract.Result<int>()) =
        (if native then int64 width else int64 (PrimitiveRules.FixedBytes name) * 8L))
    Contract.Ensures(Contract.Result<int>() = 0 || Contract.Result<int>() = 8 || Contract.Result<int>() = 16 ||
                     Contract.Result<int>() = 32 || Contract.Result<int>() = 64)
    if native then width else ByteRanges.Bits (PrimitiveRules.FixedBytes name)

[<Pure; NoCompilerInlining>]
let StackBits bits native =
    Contract.Requires(bits = 8 || bits = 16 || bits = 32 || bits = 64)
    Contract.Ensures(Contract.Result<int>() >= bits)
    Contract.Ensures(Contract.Result<int>() = (if native then bits else Math.Max(bits, 32)))
    PrimitiveRules.IntegerStackWidth bits native

[<Pure>]
let ViewOf signed =
    Contract.Ensures(int (Contract.Result<IntegerView>()) = (if signed then 1 else 2))
    if signed then IntegerView.Signed else IntegerView.Unsigned

[<Pure>]
let CompatibleStore sameKind integer (width: int) stack =
    Contract.Ensures(not (Contract.Result<bool>()) = (not sameKind || not integer && width <> stack))
    sameKind && (integer || width = stack)

// Keep the numeric encodings in the contracts independent of the IL names.
[<Pure; NoCompilerInlining>]
let LoadBits op nativeWidth =
    Contract.Requires(nativeWidth = 16 || nativeWidth = 32 || nativeWidth = 64)
    Contract.Requires(op >= 0x46 && op <= 0x4d || op >= 0x90 && op <= 0x97)
    Contract.Ensures(Contract.Result<int>() =
        (if op = 0x46 || op = 0x47 || op = 0x90 || op = 0x91 then 8
         elif op = 0x48 || op = 0x49 || op = 0x92 || op = 0x93 then 16
         elif op = 0x4a || op = 0x4b || op = 0x94 || op = 0x95 then 32
         elif op = 0x4c || op = 0x96 then 64
         else nativeWidth))
    match LanguagePrimitives.EnumOfValue<uint16, ILOpCode> (uint16 op) with
    | ILOpCode.Ldind_i1 | ILOpCode.Ldind_u1 | ILOpCode.Ldelem_i1 | ILOpCode.Ldelem_u1 -> 8
    | ILOpCode.Ldind_i2 | ILOpCode.Ldind_u2 | ILOpCode.Ldelem_i2 | ILOpCode.Ldelem_u2 -> 16
    | ILOpCode.Ldind_i4 | ILOpCode.Ldind_u4 | ILOpCode.Ldelem_i4 | ILOpCode.Ldelem_u4 -> 32
    | ILOpCode.Ldind_i8 | ILOpCode.Ldelem_i8 -> 64
    | _ -> nativeWidth

[<Pure; NoCompilerInlining>]
let LoadStackBits op nativeWidth =
    Contract.Requires(nativeWidth = 16 || nativeWidth = 32 || nativeWidth = 64)
    Contract.Requires(op >= 0x46 && op <= 0x4d || op >= 0x90 && op <= 0x97)
    Contract.Ensures(Contract.Result<int>() =
        (if op = 0x4c || op = 0x96 then 64 elif op = 0x4d || op = 0x97 then nativeWidth else 32))
    match LanguagePrimitives.EnumOfValue<uint16, ILOpCode> (uint16 op) with
    | ILOpCode.Ldind_i | ILOpCode.Ldelem_i | ILOpCode.Ldind_i8 | ILOpCode.Ldelem_i8 -> LoadBits op nativeWidth
    | _ -> 32

// Native loads retain their width even on the 16-bit model.
[<Pure>]
let LoadWidth op width =
    Contract.Requires(width = 16 || width = 32 || width = 64)
    Contract.Requires(op >= 0x46 && op <= 0x4d || op >= 0x90 && op <= 0x97)
    Contract.Ensures(Contract.Result<int>() >= LoadBits op width)
    Contract.Ensures(Contract.Result<int>() =
        (if op = 0x4d || op = 0x97 then width elif op = 0x4c || op = 0x96 then 64 else 32))
    Contract.Ensures(if op = 0x4d || op = 0x97 then Contract.Result<int>() = StackBits (LoadBits op width) true
                     else Contract.Result<int>() = StackBits (LoadBits op width) false)
    LoadStackBits op width

[<Pure>]
let SystemMath (typeName: string) (first: string) =
    Contract.Ensures(Contract.Result<bool>() = ((typeName = "System.Math" || typeName = "System.MathF") &&
        (first = "Double" || first = "Single" || first = "System.Decimal")))
    match typeName, first with
    | ("System.Math" | "System.MathF"), ("Single" | "Double" | "System.Decimal") -> true
    | _ -> false

[<Pure>]
let AbsoluteInteger (key: string) (assembly: string) =
    Contract.Requires(not (isNull assembly))
    Contract.Ensures(Contract.Result<bool>() =
        ((key = "System.Math::Abs(Int32)Int32" || key = "System.Math::Abs(Int64)Int64") &&
         (assembly = "System.Runtime" || assembly = "System.Private.CoreLib" ||
          assembly = "mscorlib" || assembly = "netstandard")))
    match key with
    | "System.Math::Abs(Int32)Int32" | "System.Math::Abs(Int64)Int64" -> PrimitiveRules.FrameworkAssembly assembly false
    | _ -> false

[<Pure; NoCompilerInlining>]
let OrderOperator (name: string) =
    Contract.Requires(not (isNull name))
    Contract.Ensures((Contract.Result<string>() = "bvslt") = (name = "op_LessThan"))
    Contract.Ensures((Contract.Result<string>() = "bvsgt") = (name = "op_GreaterThan"))
    Contract.Ensures((Contract.Result<string>() = "bvsle") = (name = "op_LessThanOrEqual"))
    Contract.Ensures((Contract.Result<string>() = "bvsge") = (name = "op_GreaterThanOrEqual"))
    Contract.Ensures(if name = "op_LessThan" || name = "op_GreaterThan" ||
                        name = "op_LessThanOrEqual" || name = "op_GreaterThanOrEqual"
                     then Contract.Result<string>() <> "" else Contract.Result<string>() = "")
    match name with
    | "op_LessThan" -> "bvslt"
    | "op_GreaterThan" -> "bvsgt"
    | "op_LessThanOrEqual" -> "bvsle"
    | "op_GreaterThanOrEqual" -> "bvsge"
    | _ -> ""

[<Pure>]
let DecimalOperator (name: string) =
    Contract.Requires(not (isNull name))
    Contract.Ensures(Contract.Result<bool>() =
        (name = "op_Equality" || name = "op_Inequality" || name = "op_LessThan" ||
         name = "op_GreaterThan" || name = "op_LessThanOrEqual" || name = "op_GreaterThanOrEqual"))
    match name with
    | "op_Equality" | "op_Inequality" -> true
    | _ -> OrderOperator name <> ""

[<Pure>]
let AcceptsDecimalArgument instance returnsDecimal (typeName: string) =
    Contract.Requires(not (isNull typeName))
    Contract.Ensures(Contract.Result<bool>() =
        (not instance && returnsDecimal && PrimitiveRules.DecimalInteger typeName true && typeName <> "Char"))
    not instance && returnsDecimal && PrimitiveRules.DecimalInteger typeName false
