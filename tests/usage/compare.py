"""Check closed claims on the host CLR and in both native-width models."""
import json
import os
from pathlib import Path
import subprocess
import sys

work = Path(sys.argv[1])
project = Path(__file__).parent / "oracle"
assembly = work / "oracle" / "Oracle.dll"
subprocess.run(["dotnet", "build", project, "-c", "Release", "-o", assembly.parent, "-v:q"], check=True)
actual = subprocess.check_output(["dotnet", assembly], text=True)
claims = dict(line.split() for line in actual.splitlines())
if len(claims) != 40 or sorted(claims.values()) != ["False"] * 20 + ["True"] * 20:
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
        if row["status"] != "refuted" or row["expectationMet"] != expectations[name]:
            sys.exit(f"Unexpected failure reason match: {row}")
        if name == "TwoFailures" and not all(x in row["message"] for x in ("returns false", "divides by zero")):
            sys.exit(f"Expected both counterexamples: {row}")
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
for root in ("Root", "BadArgument"):
    for widths in ("32,64", "64,32"):
        result = subprocess.run([
            "dotnet", work / "tool" / "DotNetProve.dll", callers, "--only", root,
            "--widths", widths, "--report", "json"
        ], text=True, stdout=subprocess.PIPE)
        report = json.loads(result.stdout)
        if result.returncode != 1 or report["error"] or report["expectationsMet"]:
            sys.exit(f"Unexpected caller run for {root} at {widths}: {report}")
        leaf = ["CallChain::Leaf(Int32)Int32"]
        edges = {"Leaf": [], "BadArgument": leaf} if root == "BadArgument" else {
            "Root": ["CallChain::Bridge(Int32)Int32"], "Bridge": leaf, "Leaf": []
        }
        pending = {(method, width) for method in edges for width in (32, 64)}
        for row in report["checks"]:
            method, width = row["method"], row["width"]
            if (method, width) not in pending or row["diagnostics"] or row["expectedFailure"]:
                sys.exit(f"Unexpected caller check: {row}")
            pending.remove((method, width))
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
            if row["status"] != status or row["dependencies"] != edges[method]:
                sys.exit(f"Incorrect dependency at {widths}: {row}")
        if pending:
            sys.exit(f"Missing transitive checks: {pending}")
print("ok   inline preconditions and transitive failures in both width orders")
