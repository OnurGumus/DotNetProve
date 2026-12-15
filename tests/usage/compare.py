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
if len(claims) != 30 or sorted(claims.values()) != ["False"] * 15 + ["True"] * 15:
    sys.exit(f"Missing .NET oracle results: {actual}")

# False claims intentionally fail. Unsupported uses are negative tests of
# the model boundary and cannot supply evidence for any of the closed claims.
unsupported = {
    "AddressValue": "a native stack address used as a value",
    "AddressArgument": "passing a native stack address to a call",
}
result = subprocess.run(["dotnet", work / "tool" / "DotNetProve.dll", assembly,
                         "--widths", "32,64", "--report", "json"], text=True, stdout=subprocess.PIPE)
report = json.loads(result.stdout)
if result.returncode != 1 or report["error"]:
    sys.exit(f"Unexpected oracle run: {report['error'] or result.returncode}")
pending = {(name, width) for name in claims.keys() | unsupported.keys() for width in [32, 64]}
for row in report["checks"]:
    name = row["method"]
    key = name, row["width"]
    if key not in pending or row["expectedFailure"] or row["diagnostics"]:
        sys.exit(f"Unexpected oracle result: {row}")
    pending.remove(key)
    if name in unsupported:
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
        if (row["suggestions"] or len(failures) != 1 or "divisor = 0" not in failures[0]
                or f"(nint {width}): divides by zero" not in failures[0]):
            sys.exit(f"Lost width-specific counterexample at {widths}: {row}")
print("ok   width-dependent discovery in both orders")
