module DotNetProve.Core.PrimitiveRules

open System.Diagnostics.Contracts
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

// Decimal operators accept Char. Convert.ToDecimal does not.
[<Pure; NoCompilerInlining>]
let DecimalInteger (name: string) allowChar =
    Contract.Requires(not (isNull name))
    Contract.Ensures(Contract.Result<bool>() =
        (name = "Byte" || name = "SByte" || name = "Int16" || name = "UInt16" || name = "Int32" ||
         name = "UInt32" || name = "Int64" || name = "UInt64" || (name = "Char" && allowChar)))
    match name with
    | "Byte" | "SByte" | "Int16" | "UInt16" | "Int32" | "UInt32" | "Int64" | "UInt64" -> true
    | "Char" -> allowChar
    | _ -> false

[<Pure; NoCompilerInlining; CompiledName("Integral")>]
let (|Integral|_|) (name: string) =
    Contract.Requires(not (isNull name))
    Contract.Ensures(Contract.Result<bool>() =
        (name = "Boolean" || name = "Char" || name = "Byte" || name = "SByte" || name = "Int16" ||
         name = "UInt16" || name = "Int32" || name = "UInt32" || name = "Int64" || name = "UInt64" ||
         name = "IntPtr" || name = "UIntPtr"))
    match name with
    | "Boolean" | "IntPtr" | "UIntPtr" -> true
    | _ -> DecimalInteger name true

[<Pure>]
let Scalar (name: string) =
    Contract.Requires(not (isNull name))
    Contract.Ensures(Contract.Result<bool>() =
        (name = "Boolean" || name = "Char" || name = "Byte" || name = "SByte" || name = "Int16" ||
         name = "UInt16" || name = "Int32" || name = "UInt32" || name = "Int64" || name = "UInt64" ||
         name = "IntPtr" || name = "UIntPtr" || name = "Single" || name = "Double"))
    match name with
    | "Single" | "Double" | Integral -> true
    | _ -> false

[<Pure>]
let Signed (name: string) =
    Contract.Requires(not (isNull name))
    Contract.Ensures(Contract.Result<bool>() =
        (name = "IntPtr" || name = "SByte" || name = "Int16" || name = "Int32" || name = "Int64"))
    match name with
    | "SByte" | "Int16" | "Int32" | "Int64" | "IntPtr" -> true
    | _ -> false

// Zero means the name alone does not determine the storage size.
[<Pure; NoCompilerInlining>]
let FixedBytes (name: string) =
    Contract.Requires(not (isNull name))
    Contract.Ensures(Contract.Result<int>() =
        (if name = "Int64" || name = "UInt64" || name = "Double" then 8
         elif name = "Int32" || name = "UInt32" || name = "Single" then 4
         elif name = "Char" || name = "Int16" || name = "UInt16" || name = "Half" then 2
         elif name = "Boolean" || name = "Byte" || name = "SByte" then 1
         else 0))
    match name with
    | "Boolean" | "Byte" | "SByte" -> 1
    | "Char" | "Int16" | "UInt16" | "Half" -> 2
    | "Int32" | "UInt32" | "Single" -> 4
    | "Int64" | "UInt64" | "Double" -> 8
    | _ -> 0

[<Pure; NoCompilerInlining>]
let StorageBytes fixedBytes systemDecimal native nativeWidth =
    Contract.Requires(fixedBytes = 0 || fixedBytes = 1 || fixedBytes = 2 || fixedBytes = 4 || fixedBytes = 8)
    Contract.Requires(nativeWidth = 16 || nativeWidth = 32 || nativeWidth = 64)
    Contract.Ensures(8L * int64 (Contract.Result<int>()) =
        int64 (if fixedBytes > 0 then fixedBytes * 8 elif systemDecimal then 128 elif native then nativeWidth else 0))
    match fixedBytes with
    | 0 when systemDecimal -> 16
    | 0 when native -> nativeWidth / 8
    | size -> size

// Fixed-width small integers are promoted. Native integers keep their target width.
[<Pure; NoCompilerInlining>]
let IntegerStackWidth bits native =
    Contract.Requires(bits = 8 || bits = 16 || bits = 32 || bits = 64)
    Contract.Ensures(Contract.Result<int>() = (if native then bits elif bits = 64 then 64 else 32))
    if not native && bits < 32 then 32 else bits

[<Pure; NoCompilerInlining>]
let FrameworkAssembly (name: string) threading =
    Contract.Requires(not (isNull name))
    Contract.Ensures(Contract.Result<bool>() =
        (name = "mscorlib" || name = "netstandard" || name = "System.Private.CoreLib" ||
         name = "System.Runtime" || (name = "System.Threading" && threading)))
    match name with
    | "System.Runtime" | "System.Private.CoreLib" | "mscorlib" | "netstandard" -> true
    | "System.Threading" -> threading
    | _ -> false
