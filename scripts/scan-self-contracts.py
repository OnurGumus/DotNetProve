"""Collect uncovered self-proof clauses across the CLI and its F# dependency."""
from collections import Counter, defaultdict
import json
from pathlib import Path
import subprocess
import sys

tool, cli = map(Path, sys.argv[1:3])
core = cli.with_name("DotNetProve.Core.dll")
selected = sys.argv[3] if len(sys.argv) > 3 else None


def scan(assembly, method=None, external=False):
    args = ["dotnet", tool, assembly, "--mutate-contracts", "--widths", "32,64",
            "--timeout", "60", "--report", "json"]
    if method:
        args.extend(["--only", method])
    proc = subprocess.run(args, stdout=subprocess.PIPE, text=True)
    if proc.returncode not in (0, 1):
        sys.exit(proc.stdout or f"Contract scan failed for {assembly}")
    result = json.loads(proc.stdout)
    if result["partial"]:
        sys.exit(f"Incomplete contract scan for {method or assembly}")
    rows = result["contracts"]
    # The external lookup only finds direct, checked callers in the CLI.
    # The exact signature has already been verified in the library itself.
    if external and not rows and result["errors"] == [f"No method matching {method}."]:
        return {}
    if result["errors"] or not rows:
        sys.exit(f"Cannot scan {method or assembly}: {result['errors']}")
    indexed = {(r["method"], r["site"], r["width"]): r for r in rows}
    pairs = {(m, site) for m, site, _ in indexed}
    expected = {(m, site, width) for m, site in pairs for width in (32, 64)}
    if len(indexed) != len(rows) or indexed.keys() != expected:
        sys.exit(f"Duplicate or missing width in scan for {method or assembly}")
    return indexed


def collect():
    if not selected or not selected.startswith("DotNetProve.Core."):
        yield from scan(cli, selected).values()
        if selected:
            return

    # Unfiltered mutation scans stay in one assembly. A clause is uncovered
    # only if neither assembly has a direct checked caller. Never let a
    # conclusive result in one assembly hide an inconclusive one in the other.
    local = scan(core, selected)
    priority = ["uncovered", "preserved", "required", "inconclusive"]
    by_method = defaultdict(set)
    for key in local:
        by_method[key[0]].add(key)
    for method, keys in by_method.items():
        external = scan(cli, method, external=True)
        if external and external.keys() != keys:
            sys.exit(f"Clause mismatch between assembly scans for {method}")
        for key in sorted(keys):
            if external:
                yield max(local[key], external[key], key=lambda row: priority.index(row["status"]))
            else:
                yield local[key]


# The CSV reader needs a clause verdict and location. Caller details in
# each underlying report describe just one of the two assemblies.
fields = ("method", "site", "width", "status", "source")
rows = [{field: row[field] for field in fields} for row in collect()]
for width in (32, 64):
    totals = Counter(r["status"] for r in rows if r["width"] == width)
    print(f"nint {width}: {sum(totals.values())} clauses {dict(totals)}", file=sys.stderr)
json.dump({"errors": [], "contracts": rows}, sys.stdout)
