module internal DotNetProve.Core.DecoderMutations

#if !SELF_PROOF
[<System.AttributeUsage(System.AttributeTargets.Method)>]
type ProveAttribute() = inherit System.Attribute()

// The numeric table is itself eligible for mutations. Give it a direct
// caller in the same assembly, including in the contracts-only build.
[<Prove>]
let MatchesOpcode (op: uint16) =
    let width = DecodeRules.EncodedSize (int op)
    // A switch has no fixed-size operand. It must never reach the fixed decoder.
    if op = 0x45us then width = 0
    else width = DecodeRules.FixedOperandSize (int op)

[<Prove>]
let MatchesConversion (op: uint16) (nativeWidth: int) =
    if nativeWidth = 16 || nativeWidth = 32 || nativeWidth = 64 then
        IntegerConversions.EncodedBits (int op) nativeWidth = IntegerConversions.TargetBits (int op) nativeWidth
    else true
#endif
