module DotNetProve.Core.NumericCalls

open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Translate numeric signatures into the operations and bounds used in the proof.
[<Pure>]
let NumericType owner =
    Contract.Ensures(Contract.Result<bool>() =
        (owner = "System.Decimal" || owner = "System.Half" || owner = "System.Single" ||
         owner = "System.Double" || owner = "System.Math" || owner = "System.MathF"))
    match owner with
    | "System.Single" | "System.Double" | "System.Half" | "System.Decimal" | "System.Math" | "System.MathF" -> true
    | _ -> false

[<Pure>]
let MathTarget owner argument =
    Contract.Ensures(Contract.Result<string>() =
        (if owner <> "System.Math" && owner <> "System.MathF" then ""
         elif argument = "Single" then "System.Single"
         elif argument = "Double" then "System.Double"
         elif argument = "System.Decimal" then argument
         else ""))
    match argument with
    | _ when not (ScalarLayout.SystemMath owner argument) -> ""
    | "Single" -> "System.Single"
    | "Double" -> "System.Double"
    | _ -> argument

[<Pure>]
let Arguments count instance boxed =
    Contract.Ensures(not (Contract.Result<bool>()) = (boxed || count < 0 || count > 2 || instance && count > 1))
    not boxed && uint32 count <= (if instance then 1u else 2u)

[<Pure>]
let FloatTest boolean (arg: string) owner (name: string) =
    Contract.Requires(arg <> null)
    Contract.Requires(name <> null)
    Contract.Ensures(Contract.Result<bool>() =
        (owner && boolean && (arg = "Single" || arg = "Double" || arg = "System.Half") && FloatRules.PredicateName name))
    owner && FloatRules.PredicateSignature boolean arg && FloatRules.PredicateName name

[<Pure>]
let DecimalTest instance (assembly: string) pair boolean (name: string) =
    Contract.Requires(assembly <> null)
    Contract.Requires(name <> null)
    Contract.Ensures(Contract.Result<bool>() =
        (not instance && pair && boolean && (assembly = "System.Runtime" ||
         assembly = "System.Private.CoreLib" || assembly = "netstandard") && ScalarLayout.DecimalOperator name))
    not instance && pair && boolean && assembly <> "mscorlib" &&
    PrimitiveRules.FrameworkAssembly assembly false && ScalarLayout.DecimalOperator name

[<Pure>]
let ConvertDecimal instance result (source: string) key =
    Contract.Requires(source <> null)
    Contract.Ensures(Contract.Result<bool>() =
        (key = "System.Convert::ToDecimal" && result && not instance && PrimitiveRules.DecimalInteger source false))
    key = "System.Convert::ToDecimal" && ScalarLayout.AcceptsDecimalArgument instance result source

// A negative result selects sign extension. Zero rejects the source type.
[<Pure>]
let DecimalInput (source: string) =
    Contract.Requires(source <> null)
    Contract.Ensures((Contract.Result<int>() = 0) = not (PrimitiveRules.DecimalInteger source true))
    Contract.Ensures((Contract.Result<int>() = -1) =
        (source = "SByte" || source = "Int16" || source = "Int32" || source = "Int64"))
    Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() <= 1)
    if not (PrimitiveRules.DecimalInteger source true) then 0
    elif PrimitiveRules.Signed source then -1
    else 1

[<Pure; NoCompilerInlining>]
let DecimalBits (source: string) =
    Contract.Requires(source <> null)
    Contract.Ensures(Contract.Result<int>() =
        (if source = "Byte" || source = "SByte" then 8
         elif source = "Char" || source = "Int16" || source = "UInt16" then 16
         elif source = "Int32" || source = "UInt32" then 32
         elif source = "Int64" || source = "UInt64" then 64
         else 0))
    if PrimitiveRules.DecimalInteger source true then ByteRanges.Bits (PrimitiveRules.FixedBytes source) else 0

[<Pure>]
let DecimalMaximum (source: string) =
    Contract.Requires(source <> null)
    Contract.Requires(DecimalBits source <> 0)
    Contract.Ensures(
        if PrimitiveRules.Signed source then Contract.Result<uint64>() = ConstantBits.Mask (DecimalBits source - 1)
        else Contract.Result<uint64>() = ConstantBits.Mask (DecimalBits source))
    IntegerConversions.Maximum (DecimalBits source) (PrimitiveRules.Signed source)

[<Pure>]
let RoundOverload name binary second =
    Contract.Ensures(not (Contract.Result<bool>()) = (name <> "Round" || binary && second <> "Int32"))
    name = "Round" && (not binary || second = "Int32")

[<Pure>]
let FloatWidth source =
    Contract.Ensures(Contract.Result<int>() =
        (if source = "Half" then 16 elif source = "Single" then 32 elif source = "Double" then 64 else 0))
    match source with
    | "Half" | "Single" | "Double" -> ByteRanges.Bits (PrimitiveRules.FixedBytes source)
    | _ -> 0

// Unsupported formats have no promoted arithmetic width.
[<Pure>]
let Promote width =
    Contract.Ensures(Contract.Result<int>() = (if width = 16 || width = 32 then 32 elif width = 64 then 64 else 0))
    if FloatRules.Format width = "" then 0 else FloatRules.ArithmeticWidth width

[<Pure>]
let ConversionWidth bits check =
    Contract.Ensures(Contract.Result<int>() =
        (if bits = 32 || bits = 64 || check && (bits = 8 || bits = 16) then bits else 0))
    match bits with
    | 8 | 16 | 32 | 64 when FloatRules.CanConvertToInteger bits check -> bits
    | _ -> 0

[<Pure>]
let FloatLimit bits signed lower =
    Contract.Requires(bits = 32 || bits = 64 || not lower && (bits = 8 || bits = 16))
    Contract.Ensures(
        if lower then Contract.Result<uint64>() = (if signed then WordShifts.Left 1UL (bits - 1) else 0UL)
        elif signed then Contract.Result<uint64>() = ConstantBits.Mask (bits - 1)
        else Contract.Result<uint64>() = ConstantBits.Mask bits)
    if lower then FloatRules.SaturationMinimum bits signed else IntegerConversions.Maximum bits signed

[<Pure>]
let FloatMask width sign =
    Contract.Requires(width = 16 || width = 32 || width = 64)
    Contract.Ensures(
        if sign then Contract.Result<uint64>() = WordShifts.Left 1UL (width - 1)
        else Contract.Result<uint64>() = ConstantBits.Mask (width - 1))
    Contract.Ensures(((Contract.Result<uint64>() &&& WordShifts.Left 1UL (width - 1)) <> 0UL) = sign)
    if sign then NumericModel.SignMask width else FloatRules.MagnitudeMask width

[<Pure>]
let FloatBinary (name: string) =
    Contract.Requires(name <> null)
    Contract.Ensures(
        if name = "op_Addition" then Contract.Result<string>() = "bvadd"
        elif name = "op_Subtraction" then Contract.Result<string>() = "bvsub"
        elif name = "op_Multiply" then Contract.Result<string>() = "bvmul"
        elif name = "op_Division" then Contract.Result<string>() = "bvsdiv"
        elif name = "op_Modulus" then Contract.Result<string>() = "bvsrem"
        else Contract.Result<string>() = ScalarLayout.OrderOperator name)
    match FloatRules.ArithmeticOperator name with
    | "" -> ScalarLayout.OrderOperator name
    | arithmetic -> arithmetic

[<Pure>]
let Arithmetic (op: string) =
    Contract.Requires(op <> null)
    Contract.Ensures(Contract.Result<bool>() =
        (op = "bvadd" || op = "bvsub" || op = "bvmul" || op = "bvsdiv" || op = "bvsrem"))
    op = "bvsrem" || NumericModel.FloatOperation op <> ""

// Unordered comparisons must negate a recognized ordered relation.
[<Pure>]
let NegateRelation (op: string) relation =
    Contract.Requires(op <> null)
    Contract.Ensures(Contract.Result<bool>() =
        (relation <> "" && (op = "bvuge" || op = "bvule" || op = "bvugt" || op = "bvult")))
    NumericModel.Unordered op && relation <> ""
