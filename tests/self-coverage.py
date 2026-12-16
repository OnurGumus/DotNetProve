"""Check the actual verdicts before updating or comparing the self-proof snapshot."""
import json
import sys

# These definitions exist only under SELF_PROOF. Count production methods
# once by full signature, regardless of native width and contract count.
references = {
    "ConstantBits::ReferenceMask(Int32)UInt64",
    "ConstantBits::ReferenceSignExtend(UInt64,Int32)Int64",
    "ConstantBits::ReferenceCanFold(UInt64,UInt64,Int32)Boolean",
    "IlDecoder::EncodedSize(Int32)Int32",
    "IntegerConversions::EncodedBits(Int32,Int32)Int32",
}
report = json.load(open(sys.argv[1], encoding="utf-8"))
if report["error"] or not report["expectationsMet"]:
    sys.exit(f"Failed self-check: {report['error'] or 'unmet expectation'}")
seen = {32: set(), 64: set()}
for check in report["checks"]:
    width, signature = check["width"], check["signature"]
    if (check["status"] != "proved" or not check["expectationMet"] or check["expectedFailure"] or check["diagnostics"]
            or check["problems"] or width not in seen or signature in seen[width]):
        sys.exit(f"Unexpected self-check: {check}")
    seen[width].add(signature)
    print(f"ok   {check['method']} (nint {width}): {check['message']}")
if seen[32] != seen[64]:
    sys.exit(f"Missing width for {seen[32] ^ seen[64]}")
# A caller can only rely on a contract proved in the same width model.
# Include full signatures so an overload cannot stand in for the dependency.
for check in report["checks"]:
    missing = set(check["dependencies"]) - seen[check["width"]]
    if missing:
        sys.exit(f"Missing dependencies of {check['signature']} at {check['width']} bits: {missing}")
missing_references = references - seen[32]
if missing_references:
    sys.exit(f"Missing self-proof references: {missing_references}")
production = seen[32] - references
if len(production) < 500:
    sys.exit(f"Only {len(production)} production methods proved, expected at least 500")
print(f"ok   {len(production)} production methods and {len(references)} references proved at 32 and 64 bits",
      file=sys.stderr)
