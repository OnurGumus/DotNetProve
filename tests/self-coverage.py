"""Check the actual verdicts before updating or comparing the self-proof snapshot."""
import json
import sys

# These definitions exist only under SELF_PROOF. Count production methods
# once by full signature, regardless of native width and contract count.
references = {
    "ConstantBits::ReferenceMask", "ConstantBits::ReferenceSignExtend",
    "ConstantBits::ReferenceCanFold", "IlDecoder::EncodedSize", "IntegerConversions::EncodedBits",
}
report = json.load(open(sys.argv[1], encoding="utf-8"))
if report["error"] or not report["expectationsMet"]:
    sys.exit(f"Failed self-check: {report['error'] or 'unmet expectation'}")
seen = {32: set(), 64: set()}
for check in report["checks"]:
    width, signature = check["width"], check["signature"]
    if (check["status"] != "proved" or check["expectedFailure"] or check["diagnostics"]
            or check["problems"] or width not in seen or signature in seen[width]):
        sys.exit(f"Unexpected self-check: {check}")
    seen[width].add(signature)
    print(f"ok   {check['method']} (nint {width}): {check['message']}")
if seen[32] != seen[64]:
    sys.exit(f"Missing width for {seen[32] ^ seen[64]}")
production = {s for s in seen[32] if s.split("(")[0] not in references}
if len(production) < 100:
    sys.exit(f"Only {len(production)} production methods proved, expected at least 100")
print(f"ok   {len(production)} production methods and {len(seen[32] - production)} references proved at 32 and 64 bits",
      file=sys.stderr)
