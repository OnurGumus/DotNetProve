module DotNetProve.Core.IntegerConversions

open System
open System.Diagnostics.Contracts
open type System.Reflection.Metadata.ILOpCode
open DotNetProve.Core.IlRules
#if CHECK_USAGE
open DotNetProve.Core.Checks
#endif

#if CONTRACTS_FULL
// The reference groups the encodings independently of the enum names.
// A native conversion uses nativeWidth. Zero means no integer destination.
[<Pure; NoCompilerInlining>]
let internal EncodedBits op nativeWidth =
    match op with
    | 0x67 | 0x82 | 0x86 | 0xb3 | 0xb4 | 0xd2 -> 8
    | 0x68 | 0x83 | 0x87 | 0xb5 | 0xb6 | 0xd1 -> 16
    | 0x69 | 0x6d | 0x84 | 0x88 | 0xb7 | 0xb8 -> 32
    | 0x6a | 0x6e | 0x85 | 0x89 | 0xb9 | 0xba -> 64
    | 0x8a | 0x8b | 0xd3 | 0xd4 | 0xd5 | 0xe0 -> nativeWidth
    | _ -> 0
#endif

[<Pure; NoCompilerInlining>]
let TargetBits op nativeWidth =
    Contract.Requires(op >= 0 && op <= 65535)
    Contract.Requires(nativeWidth = 16 || nativeWidth = 32 || nativeWidth = 64)
#if CONTRACTS_FULL
    Contract.Ensures(Contract.Result<int>() = EncodedBits op nativeWidth)
#endif
    match op with
    | Opcode Conv_i1 | Opcode Conv_u1 | Opcode Conv_ovf_i1 | Opcode Conv_ovf_u1
    | Opcode Conv_ovf_i1_un | Opcode Conv_ovf_u1_un -> 8
    | Opcode Conv_i2 | Opcode Conv_u2 | Opcode Conv_ovf_i2 | Opcode Conv_ovf_u2
    | Opcode Conv_ovf_i2_un | Opcode Conv_ovf_u2_un -> 16
    | Opcode Conv_i4 | Opcode Conv_u4 | Opcode Conv_ovf_i4 | Opcode Conv_ovf_u4
    | Opcode Conv_ovf_i4_un | Opcode Conv_ovf_u4_un -> 32
    | Opcode Conv_i8 | Opcode Conv_u8 | Opcode Conv_ovf_i8 | Opcode Conv_ovf_u8
    | Opcode Conv_ovf_i8_un | Opcode Conv_ovf_u8_un -> 64
    | Opcode Conv_i | Opcode Conv_u | Opcode Conv_ovf_i | Opcode Conv_ovf_u
    | Opcode Conv_ovf_i_un | Opcode Conv_ovf_u_un -> nativeWidth
    | _ -> 0

[<Pure>]
let SignedTarget op =
    Contract.Requires(op >= 0 && op <= 65535)
    Contract.Ensures(Contract.Result<bool>() =
        (op >= 0x67 && op <= 0x6a || op >= 0x82 && op <= 0x85 || op = 0x8a || op = 0xb3 || op = 0xb5 ||
         op = 0xb7 || op = 0xb9 || op = 0xd3 || op = 0xd4))
    match op with
    | Opcode Conv_i1 | Opcode Conv_i2 | Opcode Conv_i4 | Opcode Conv_i8 | Opcode Conv_i
    | Opcode Conv_ovf_i1 | Opcode Conv_ovf_i2 | Opcode Conv_ovf_i4 | Opcode Conv_ovf_i8 | Opcode Conv_ovf_i
    | Opcode Conv_ovf_i1_un | Opcode Conv_ovf_i2_un | Opcode Conv_ovf_i4_un | Opcode Conv_ovf_i8_un
    | Opcode Conv_ovf_i_un -> true
    | _ -> false

// The .un suffix changes the input interpretation independently of the result.
[<Pure>]
let CheckedUnsignedSource op =
    Contract.Requires(op >= 0 && op <= 65535)
    Contract.Ensures(Contract.Result<bool>() = (op >= 0x82 && op <= 0x8b))
    match op with
    | Between Conv_ovf_i1_un Conv_ovf_u_un -> true
    | _ -> false

// Promote bytes and shorts to Int32. Keep native results at the native
// width even on a 16-bit target.
[<Pure>]
let StackBits op nativeWidth =
    Contract.Requires(op >= 0 && op <= 65535)
    Contract.Requires(nativeWidth = 16 || nativeWidth = 32 || nativeWidth = 64)
#if CONTRACTS_FULL
    Contract.Ensures(
        if EncodedBits op 0 = 0 then Contract.Result<int>() = EncodedBits op nativeWidth
        elif EncodedBits op 0 = 64 then Contract.Result<int>() = 64
        else Contract.Result<int>() = 32)
#endif
    let bits = TargetBits op nativeWidth
    match op with
    | Opcode Conv_i | Opcode Conv_u | Opcode Conv_ovf_i | Opcode Conv_ovf_u
    | Opcode Conv_ovf_i_un | Opcode Conv_ovf_u_un -> bits
    | _ when bits > 0 && bits < 32 -> 32
    | _ -> bits

// Endpoint bit patterns for saturating casts. The exclusive upper bound
// is Maximum + 1 in unbounded arithmetic, including for UInt64.
[<Pure; NoCompilerInlining>]
let Minimum bits signed =
    Contract.Requires(bits >= 1 && bits <= 64)
    Contract.Ensures(Contract.Result<uint64>() =
        (if signed then ConstantBits.Mask bits ^^^ ConstantBits.Mask (bits - 1) else 0UL))
    if signed then 1UL <<< (bits - 1) else 0UL

[<Pure; NoCompilerInlining>]
let Maximum bits signed =
    Contract.Requires(bits >= 1 && bits <= 64)
    Contract.Ensures(
        if signed then Contract.Result<uint64>() = WordShifts.Left 1UL (bits - 1) - 1UL
        elif bits = 64 then Contract.Result<uint64>() = UInt64.MaxValue
        else Contract.Result<uint64>() = WordShifts.Left 1UL bits - 1UL)
    ConstantBits.Mask bits >>> (if signed then 1 else 0)
