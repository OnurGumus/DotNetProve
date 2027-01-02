#!/usr/bin/env python3
"""Prove the C# and F# specs about lists of objects and collection interfaces.

Usage: check.py <work directory>
"""
import json
import subprocess
import sys
from pathlib import Path

work = Path(sys.argv[1]).resolve()
tests = Path(__file__).resolve().parent.parent
# Proofs about these depend on no assumption.
CERTAIN = {"AddedCar", "StartBothDistinct", "TwoDistinct", "StartDistinctArray", "NewCarIsNew", "AddedItems", "AddThenLeave",
           "LocalSet", "startBothDistinct", "sumAdded"}

for name, specs in (("collection-interfaces", 131), ("collection-interfaces-fsharp", 25)):
    out = work / name
    project = next((tests / name).glob("*.?sproj"))
    subprocess.run(["dotnet", "build", project, "-c", "Release", "-o", out, "-v:q", "-nologo"], check=True)
    run = subprocess.run(["dotnet", work / "tool/DotNetProve.dll", out / "Specs.dll", "--widths", "32,64", "--report", "json"],
                         capture_output=True, text=True)
    if not run.stdout.startswith("{"):
        sys.exit(f"no report (exit {run.returncode})\n{run.stdout}{run.stderr}")
    checks = json.loads(run.stdout)["checks"]
    wrong = [c for c in checks if not c["expectationMet"]]
    for check in wrong:
        print(check["method"], check["width"], check["message"])
    if wrong or run.returncode or len(checks) != 2 * specs:
        sys.exit(f"{name}: {len(wrong)} of {len(checks)} checks differ (expected {2 * specs} checks)")
    for check in checks:
        kinds = {a["kind"] for a in check["assumptions"]}
        if kinds - {"collection"} or check["method"] in CERTAIN and check["status"] != "proved":
            sys.exit(f"{name}: unexpected assumptions for {check['method']}: {check['status']} {kinds}")
    print(f"ok   {name}: {len(checks)} checks at both widths")
