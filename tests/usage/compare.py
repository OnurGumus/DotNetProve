"""Check closed claims on the host CLR and in both native-width models."""
import json
import os
from pathlib import Path
import subprocess
import sys

work = Path(sys.argv[1])
project = Path(__file__).parent / "oracle"
assembly = work / "oracle" / "Oracle.dll"


def compare_editor(dll, report, *args):
    """Match every editor badge against the JSON verdict at the same width."""
    proc = subprocess.run(["dotnet", work / "tool" / "DotNetProve.dll", dll, "--report", "msbuild", *args],
                          env=dict(os.environ, DOTNETPROVE_EDITOR="1", DOTNETPROVE_LINE_COVERAGE="1"),
                          text=True, stdout=subprocess.PIPE)
    if proc.returncode != (0 if report["expectationsMet"] else 1):
        sys.exit(f"Editor exit code disagrees with JSON: {proc.stdout}")
    pending = {(c["assembly"], c["signature"], c["width"]): c for c in report["checks"]}
    for line in proc.stdout.splitlines():
        if not line.startswith("PROVE_EDITOR "):
            continue
        editor = json.loads(line.removeprefix("PROVE_EDITOR "))
        check = pending.pop((editor["assembly"], editor["method"], editor["width"]), None)
        if check is None or editor["ok"] != check["expectationMet"]:
            sys.exit(f"Unexpected editor result: {editor}")
        proved = check["status"] == "proved" and check["expectationMet"] and not check["expectedFailure"]
        if check["method"] == "LimitedAssumption":
            if not editor["reached"] or editor["coverageConditional"] != (check["status"] == "conditional"):
                sys.exit(f"Editor coverage disagrees with JSON: {editor} vs {check}")
        if editor["proved"] != proved:
            sys.exit(f"Editor proof disagrees with JSON: {editor} vs {check}")
    if pending:
        sys.exit(f"Missing editor results: {list(pending)}")


subprocess.run(["dotnet", "build", project, "-c", "Release", "-o", assembly.parent, "-v:q"], check=True)
actual = subprocess.check_output(["dotnet", assembly], text=True)
claims = dict(line.split() for line in actual.splitlines())
if len(claims) != 44 or sorted(claims.values()) != ["False"] * 22 + ["True"] * 22:
    sys.exit(f"Missing .NET oracle results: {actual}")

# False claims intentionally fail. Unsupported uses are negative tests of
# the model boundary and cannot supply evidence for any of the closed claims.
unsupported = {
    "AddressValue": "a native stack address used as a value",
    "AddressArgument": "passing a native stack address to a call",
}
expectations = {
    "Trailing": False, "Empty": False, "Blank": False, "Spaced": True, "Matched": True,
    "AnyFailure": True, "TwoFailures": False, "Omitted": True, "NamedOnly": True,
    "BothReasons": True, "EitherFailure": True, "MisleadingInput": False, "LiteralUnknown": True,
    "LocationOnly": False, "NamedInput": True, "PartialInput": False, "PrefixOnly": False, "SkipReason": True,
    "OnlyThrows": True, "OnlyOverflows": True,
}
result = subprocess.run(["dotnet", work / "tool" / "DotNetProve.dll", assembly,
                         "--widths", "32,64", "--report", "json"], text=True, stdout=subprocess.PIPE)
report = json.loads(result.stdout)
if result.returncode != 1 or report["error"]:
    sys.exit(f"Unexpected oracle run: {report['error'] or result.returncode}")
pending = {(name, width) for name in claims.keys() | unsupported.keys() | expectations.keys() for width in [32, 64]}
for row in report["checks"]:
    name = row["method"]
    key = name, row["width"]
    if key not in pending or row["expectedFailure"] != (name in expectations) or row["diagnostics"]:
        sys.exit(f"Unexpected oracle result: {row}")
    pending.remove(key)
    if name in expectations:
        status = "skipped" if name in ("PrefixOnly", "SkipReason") else "refuted"
        if row["status"] != status or row["expectationMet"] != expectations[name]:
            sys.exit(f"Unexpected failure reason match: {row}")
        if name in ("TwoFailures", "BothReasons", "EitherFailure", "MisleadingInput"):
            problems = row["problems"]
            if len(problems) != 2 or not all(any(p["message"].startswith(reason) for p in problems)
                                             for reason in ("returns false", "divides by zero")):
                sys.exit(f"Expected both counterexamples: {row}")
            if name == "MisleadingInput" and not all('text = "returns false"' in p["message"] for p in problems):
                sys.exit(f"Missing misleading witness: {row}")
            for problem in problems:
                zero = "n = 0 (0x0)" in problem["counterexample"]
                if zero != problem["message"].startswith("divides by zero"):
                    sys.exit(f"Wrong input for division or false return: {row}")
        if name in ("OnlyThrows", "OnlyOverflows") and len(row["problems"]) != 1:
            sys.exit(f"Throwing division also produced a return value: {row}")
        if name == "LiteralUnknown" and 'text = "z3 says unknown"' not in row["message"]:
            sys.exit(f"Missing unknown text in witness: {row}")
    elif name in unsupported:
        if row["status"] != "skipped" or unsupported[name] not in row["message"]:
            sys.exit(f"Unexpected address handling: {row}")
    elif claims[name] == "True":
        if row["status"] != "proved":
            sys.exit(f"True on .NET: {row}")
    elif row["status"] != "refuted" or not row["message"].startswith("returns false at Oracle::"):
        sys.exit(f"False on .NET: {row}")
if pending:
    sys.exit(f"Missing oracle results: {pending}")
print(f"ok   {len(claims)} .NET results at both widths and {len(unsupported)} unsupported address uses")

print(f"ok   {len(expectations)} expected failure cases at both widths")
compare_editor(assembly, report, "--widths", "32,64")
print("ok   JSON and editor agree on proofs, counterexamples, skips and expected failures")

# ArrayTypes has two unannotated Read overloads. Discovery examines both
# without suggesting edits. An ordinary proof run has nothing to check.
plain = work / "selection" / "ArrayTypes.dll"
subprocess.run(["dotnet", "build", project.parents[1] / "array-types", "-c", "Release",
                "-o", plain.parent, "-v:q"], check=True)


def check_selection(dll, code, *, only=None, examined=None, status=None, error=None):
    args = ["dotnet", work / "tool" / "DotNetProve.dll", dll, "--widths", "32,64"]
    if only is not None:
        args.extend(["--only", only])
    if examined is not None:
        args.append("--suggest")
    for mode in ("json", "msbuild", "text"):
        run = subprocess.run([*args, "--report", mode], text=True, capture_output=True)
        if run.returncode != code:
            sys.exit(f"Wrong exit for {run.args}: {run.returncode} {run.stdout} {run.stderr}")
        if mode == "msbuild" and ("error PROVE003:" in run.stdout) != (error is not None):
            sys.exit(f"Wrong empty selection diagnostic: {run.stdout}")
        if mode != "json":
            continue
        result = json.loads(run.stdout)
        if result["expectationsMet"] != (code == 0) or result["error"] != error:
            sys.exit(f"Wrong selection outcome: {result}")
        rows = [(r["method"], r["width"], r["status"], r["expectationMet"]) for r in result["checks"]]
        expected = [] if status is None else [(only, w, status, code == 0) for w in (32, 64)]
        if rows != expected:
            sys.exit(f"Unexpected checks: {result}")
        methods = result["discovery"]["methods"] if examined else []
        if examined and (len(methods) != examined or any(
                entry["name"] != "Read" or entry["suggestions"] or
                not any(a["level"] == "No suggestion" and "skipped" in a["text"] for a in entry["advice"])
                for entry in methods)):
            sys.exit(f"Missing discovery reason: {result}")
        discovery = None if examined is None else {"widths": [32, 64], "examined": examined, "methods": methods}
        if result["discovery"] != discovery:
            sys.exit(f"Wrong discovery coverage: {result}")


check_selection(plain, 1, error="No checks found (is CONTRACTS_FULL defined?)")
check_selection(plain, 1, only="Read", error="No spec named Read")
check_selection(plain, 0, examined=2)
check_selection(plain, 0, only="Read", examined=2)
check_selection(plain, 1, only="Missing", examined=0, error="No method named Missing")
check_selection(assembly, 1, only="Assume", examined=0, error="No eligible method named Assume for discovery or proof")
check_selection(assembly, 0, only="ShiftSign", examined=0, status="proved")
check_selection(assembly, 1, only="ShiftLosesSign", examined=0, status="refuted")
check_selection(assembly, 0, only="Matched", status="refuted")
check_selection(assembly, 1, only="TwoFailures", status="refuted")
print("ok   proof selection, discovery and failed expectations agree across all three reports")

# An explicitly empty or replaced filter could otherwise run an unrelated
# passing spec. A command-line name can still override the environment.
for options in ([], ["--only", ""], ["--only", "  "], ["--only", "Missing", "--only", "ShiftSign"],
                ["--only", "ShiftSign"]):
    run = subprocess.run(["dotnet", work / "tool" / "DotNetProve.dll", assembly, "--report", "json", *options],
                         env=dict(os.environ, PROVE_ONLY=""), text=True, capture_output=True)
    if options == ["--only", "ShiftSign"]:
        if run.returncode or [r["method"] for r in json.loads(run.stdout)["checks"]] != ["ShiftSign"]:
            sys.exit(f"Explicit filter failed to override PROVE_ONLY: {run}")
    elif run.returncode != 2 or run.stdout or "--only" not in run.stderr:
        sys.exit(f"Invalid method filter accepted: {run}")
print("ok   empty and repeated filters cannot silently change proof selection")

# Exercise the retry and on-disk cache readers through their real callers.
if "DOTNETPROVE_USAGE_DIR" in os.environ:
    invoice = work / "invoice" / "Invoice.dll"
    subprocess.run(["dotnet", "build", project.parent / "invoice", "-c", "Release",
                    "-o", invoice.parent, "-v:q"], check=True)
    cache = work / "invoice.cache"
    for attempt in range(2):
        result = subprocess.run(["dotnet", work / "tool" / "DotNetProve.dll", invoice,
                                 "--widths", "32,64", "--report", "json"], check=True,
                                env=dict(os.environ, DOTNETPROVE_CACHE_FILE=str(cache)),
                                text=True, stdout=subprocess.PIPE)
        report = json.loads(result.stdout)
        checks = report["checks"]
        if (report["error"] or sorted(c["width"] for c in checks) != [32, 64]
                or any(c["method"] != "LargeInvoice" or c["status"] != "proved" or c["diagnostics"]
                       or c["expectedFailure"] or c["problems"] for c in checks)):
            sys.exit(f"Unexpected invoice result on attempt {attempt + 1}: {report}")
        if not cache.is_file():
            sys.exit("Missing invoice cache")
    hits = {line.split()[1] for path in Path(os.environ["DOTNETPROVE_USAGE_DIR"]).glob("*.hits")
            for line in path.read_text().splitlines()}
    missing = {"AfterTrial", "CacheSize", "UnsignedDivision"} - hits
    if missing:
        sys.exit(f"Missing caller checks: {sorted(missing)}")
    print("ok   decimal witness retry with a cold and warm cache at both widths")

# An empty or conflicting proposal must not stop discovery from checking the
# remaining widths. A completely safe body needs no speculative division guard.
for widths in ("32,64", "64,32"):
    report = json.loads(subprocess.check_output([
        "dotnet", work / "tool" / "DotNetProve.dll", assembly, "--only", "DivideByInput",
        "--suggest", "--suggest-budget", "5000", "--widths", widths, "--report", "json"
    ], text=True))
    rows = report["discovery"]["methods"]
    by_type = {row["method"].split("::")[0]: row for row in rows}
    if report["error"] or len(rows) != 3 or by_type.keys() != {"Guarded", "FailsOn32", "FailsOn64"}:
        sys.exit(f"Incomplete width-dependent discovery at {widths}: {report}")
    if by_type["Guarded"]["advice"] or any("Requires" in s for s in by_type["Guarded"]["suggestions"]):
        sys.exit(f"Spurious guard at {widths}: {by_type['Guarded']}")
    for width in (32, 64):
        row = by_type[f"FailsOn{width}"]
        failures = [note["text"] for note in row["advice"] if note["level"] == "Refuted"]
        # Either width can contribute a type to the common exception list.
        # A guard must still be withheld and the failing width identified.
        if (row["suggestions"] != ["[Throws(typeof(global::System.DivideByZeroException))]"]
                or len(failures) != 1 or "divisor = 0" not in failures[0]
                or f"(nint {width}): divides by zero" not in failures[0]):
            sys.exit(f"Lost width-specific counterexample at {widths}: {row}")
print("ok   width-dependent discovery in both orders")

# --only must schedule the contracts reached through an unannotated call.
# At 32 bits Leaf breaks its postcondition, so even Root must lose its proof.
callers = work / "callers-test" / "Callers.dll"
subprocess.run(["dotnet", "build", project.parent / "callers", "-c", "Release",
                "-o", callers.parent, "-v:q"], check=True)


def caller_checks(root, widths, edges, *options, success=False):
    result = subprocess.run([
        "dotnet", work / "tool" / "DotNetProve.dll", callers, "--only", root,
        "--widths", widths, "--report", "json", *options
    ], text=True, stdout=subprocess.PIPE)
    report = json.loads(result.stdout)
    if result.returncode != int(not success) or report["error"] or report["expectationsMet"] != success:
        sys.exit(f"Unexpected caller run for {root} at {widths}: {report}")
    if root == "LimitedAssumption" or (root == "Forward" and widths == "16,32,64"):
        compare_editor(callers, report, "--only", root, "--widths", widths, *options)
    pending = {(method, int(width)) for method in edges for width in widths.split(",")}
    for row in report["checks"]:
        method, width = row["method"], row["width"]
        if (method, width) not in pending or row["diagnostics"] or row["expectedFailure"]:
            sys.exit(f"Unexpected caller check: {row}")
        pending.remove((method, width))
        if row["dependencies"] != edges[method]:
            sys.exit(f"Incorrect dependency at {widths}: {row}")
        yield method, width, row
    if pending:
        sys.exit(f"Missing transitive checks: {pending}")


for method, width, row in caller_checks("LimitedAssumption", "32,64", {"LimitedAssumption": []}, success=True):
    if row["status"] != ("bounded" if width == 32 else "conditional") or not row["assumptions"]:
        sys.exit(f"Missing bounded or conditional evidence: {row}")
print("ok   bounded evidence takes precedence over assumptions in editor coverage")

leaf = ["CallChain::Leaf(Int32)Int32"]
for root in ("Root", "BadArgument"):
    for widths in ("32,64", "64,32"):
        edges = {"Leaf": [], "BadArgument": leaf} if root == "BadArgument" else {
            "Root": ["CallChain::Bridge(Int32)Int32"], "Bridge": leaf, "Leaf": []
        }
        for method, width, row in caller_checks(root, widths, edges):
            if method == "BadArgument":
                status = "refuted"
                if "breaks the Requires of CallChain::Leaf at CallChain::Inline" not in row["message"]:
                    sys.exit(f"Missing inline precondition failure: {row}")
            elif width == 64:
                status = "proved"
            elif method == "Leaf":
                status = "refuted"
                if "breaks its Ensures" not in row["message"] or "value = 0" not in row["message"]:
                    sys.exit(f"Missing bad return value: {row}")
            else:
                status = "dependency_unproved"
            if row["status"] != status:
                sys.exit(f"Incorrect dependency at {widths}: {row}")
print("ok   inline preconditions and transitive failures in both width orders")

# Select Inline itself without enabling inference. Its failing call is
# independent of the width-specific failure in Leaf.
for method, width, row in caller_checks("Inline", "32,64", {"Inline": leaf, "Leaf": []}, "--check-callers"):
    if method == "Inline" and (row["status"] != "refuted" or row["suggestions"] is not None or
                               "breaks the Requires of CallChain::Leaf at CallChain::Inline" not in row["message"]):
        sys.exit(f"Missing unannotated caller at {width}: {row}")
print("ok   --check-callers selects an unannotated C# method without inference")

# An exact result at 64 bits must neither supply suggestions for a narrow
# caller nor replace its failing termination proof during the recursive pass.
for widths in ("16,32,64", "64,32,16", "32", "64"):
    edges = {"Forward": ["WidthEvidence::Limited(Int32)Int32"], "Limited": []}
    for method, width, row in caller_checks("Forward", widths, edges, "--infer", success=widths == "64"):
        if method == "Forward":
            status = "proved" if width == 64 else "dependency_unproved"
            suggestion = ["Contract.Ensures(Contract.Result<int>() == 0);"] if width == 64 else None
            if row["suggestions"] != suggestion:
                sys.exit(f"Wrong inferred contract at {widths}: {row}")
        else:
            status = {16: "refuted", 32: "bounded", 64: "proved"}[width]
        if row["status"] != status:
            sys.exit(f"Wrong dependency evidence at {widths}: {row}")

    cycle = {"Left": ["WidthEvidence::Right(Int32)Int32"], "Right": ["WidthEvidence::Left(Int32)Int32"]}
    for method, width, row in caller_checks("Left", widths, cycle, success=widths == "64"):
        if row["status"] != ("proved" if width == 64 else "refuted"):
            sys.exit(f"Wrong recursive verdict at {widths}: {row}")
        if width != 64 and "Prove.Decreases measure that doesn't go down" not in row["message"]:
            sys.exit(f"Missing recursive failure at {widths}: {row}")
print("ok   width-specific inference, bounded dependencies and mutual recursion in both orders")

# A speculative mismatch must not create a witness or hide an independent fault.
uncertain = "skipped: contracts or loop invariants allow different results"
for root, helper, status, reason, witness in [
    ("WeakComparison", "Weak", "skipped", uncertain, None),
    ("ExactComparison", "Exact", "proved", "proved", None),
    ("WeakLoop", None, "skipped", uncertain, None),
    ("WeakFold", None, "skipped", "skipped: fold invariant inconclusive", None),
    ("ConcreteComparison", None, "refuted", "different results for the same arguments", "first call ObligationCases::Offset"),
    ("MixedComparison", "Weak", "refuted", "divides by zero", "n = 0"),
    ("MixedFold", None, "refuted", "fails a Contract.Assert", "divisor = 0"),
]:
    edges = {root: []}
    if helper:
        edges[helper] = []
        edges[root] = [f"ObligationCases::{helper}(Int32)Int32"]
    for method, width, row in caller_checks(root, "32,64", edges, success=status == "proved"):
        if method == helper:
            if row["status"] != "proved":
                sys.exit(f"Unproved comparison helper: {row}")
            continue
        if row["status"] != status or not row["message"].startswith(reason):
            sys.exit(f"Wrong obligation outcome: {row}")
        problems = row["problems"]
        if len(problems) != int(witness is not None):
            sys.exit(f"Unexpected obligation failures: {row}")
        if witness and not any(value.startswith(witness) for value in problems[0]["counterexample"]):
            sys.exit(f"Missing concrete witness: {row}")
print("ok   inconclusive folds and comparisons preserve independent counterexamples")
