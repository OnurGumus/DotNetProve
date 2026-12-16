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
callers = {
    "CallerProofs::RunOutcome(Int32,Boolean,Int32,Boolean,Int32)Boolean": {
        "ResultPolicy::Missing(Int32,Boolean,Int32,Boolean)Boolean",
        "ResultPolicy::Success(Boolean,Int32)Boolean",
    },
    "CallerProofs::FailureExpectation(Boolean,Boolean,Boolean,Boolean,Int32,Boolean,Boolean,Boolean)Boolean": {
        "ResultPolicy::Expected(Boolean,Boolean,Boolean,Boolean,Boolean)Boolean",
        "ResultPolicy::ReasonMatches(Int32,Boolean)Boolean",
    },
    "CallerProofs::ObligationOutcome(Int32,Boolean,Boolean,Int32,Int32,Int32)Boolean": {
        "ResultPolicy::Inconclusive(Int32,Boolean,Boolean)Int32",
        "ResultPolicy::UncertainComparison(Boolean,Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::ReportedOutcome(String,Int32,Boolean,Boolean,Boolean,Boolean,Boolean,Boolean,Boolean)Boolean": {
        "ResultPolicy::Status(Boolean,Boolean,Boolean,Boolean,Boolean,Boolean,Boolean)String",
        "ResultPolicy::EditorProof(Int32,Boolean,Boolean,String)Boolean",
    },
    "CallerProofs::DependencyEvidence(Int32,Int32,String,Boolean,Boolean)Boolean": {
        "ResultPolicy::VerifiedAt(Int32,Int32,String)Boolean",
        "ProofRules::BlocksCaller(Int32,Int32,String,Boolean,Boolean)Boolean",
    },
    "CallerProofs::KnownOperation(String)Boolean": {"WorkerRules::AtomicOperation(String)String"},
    "CallerProofs::KnownWitnessPart(Int32,Int32,Int32,Boolean)Boolean":
        {"MachineRules::WitnessKind(Int32,Int32,Int32,Boolean)WitnessPart"},
    "CallerProofs::KnownReachability(String)Boolean": {"SolverProtocol::Coverage(String)Reachability"},
    "CallerProofs::BatchDisposition(Int32,Int32,Int32,Boolean,Boolean)Boolean": {
        "QueryPlan::Complete(Int32,Int32,Int32,Boolean,Boolean)BatchResult",
    },
    "CallerProofs::CacheEvidence(String,String,Int32,Int32,Boolean)Boolean": {
        "QueryPlan::Complete(Int32,Int32,Int32,Boolean,Boolean)BatchResult",
        "QueryPlan::Match(String,SolverAnswer)Boolean",
        "QueryPlan::TryMemory(String,Boolean)Boolean",
        "SolverRules::CacheMatch(SolverAnswer,SolverAnswer)Boolean",
        "SolverRules::ParseAnswer(String)SolverAnswer",
    },
    "CallerProofs::CacheLookup(Boolean,Boolean,Int32,Int32)Boolean": {
        "QueryPlan::Reuse(Boolean,Boolean,Int32,Int32)Int32",
    },
    "CallerProofs::ObligationRetry(String,Int32,Int32)Boolean": {
        "SolverProtocol::QuantifiedSeconds(Int32,Int32)Int32",
        "QueryPlan::RetryBudget(String,Int32,Int32)Int32",
        "SolverTimeout::Milliseconds(Int32)Int32",
    },
    "CallerProofs::CoverageRetry(String,Int32,Boolean,Boolean)Boolean": {
        "QueryPlan::CoverageBudget(Int32,Boolean,Boolean)Int32",
        "QueryPlan::RetryBudget(String,Int32,Int32)Int32",
    },
    "CallerProofs::StoreByteFits(Int32,Int32,Int32)Boolean": {
        "NumericModel::StoreWidth(Int32,Int32)Int32",
        "ByteRanges::ByteLow(Int32)Int32",
        "StorageLayout::ByteHigh(Int32)Int32",
    },
    "World::ArgumentBoundary(String,Int32)Boolean": {"World::ArgumentEnd(String,Int32)Int32"},
}
with open(sys.argv[1], encoding="utf-8") as source:
    try:
        report = json.load(source)
    except json.JSONDecodeError as error:
        sys.exit(f"Invalid self-proof report ({error}): {error.doc[:2000]}")
if report["error"]:
    sys.exit(f"Failed self-check: {report['error']}")
if not report["expectationsMet"]:
    for check in report["checks"]:
        if not check["expectationMet"] or check["status"] != "proved":
            print(f"FAIL {check['signature']} (nint {check['width']}) "
                  f"{check['status']}: {check['message']}", file=sys.stderr)
    sys.exit("Failed self-check: unmet expectation")
seen = {32: set(), 64: set()}
for check in report["checks"]:
    width, signature = check["width"], check["signature"]
    if (check["status"] != "proved" or not check["expectationMet"] or check["expectedFailure"] or check["diagnostics"]
            or check["problems"] or width not in seen or signature in seen[width]):
        sys.exit(f"Unexpected self-check: {check}")
    seen[width].add(signature)
    missing = callers.get(signature, set()) - set(check["dependencies"])
    if missing:
        sys.exit(f"{signature} no longer checks {missing} at {width} bits")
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
missing_callers = callers.keys() - seen[32]
if missing_callers:
    sys.exit(f"Missing self-proof callers: {missing_callers}")
production = seen[32] - references - callers.keys()
if len(production) < 503:
    sys.exit(f"Only {len(production)} production methods proved, expected at least 503")
print(f"ok   {len(production)} production methods, {len(references)} references and "
      f"{len(callers)} caller checks proved at 32 and 64 bits", file=sys.stderr)
