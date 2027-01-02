#!/usr/bin/env python3
"""Prove the C# and F# specs about immutable collections.

Usage: check.py <work directory>
"""
import json
import subprocess
import sys
from pathlib import Path

work = Path(sys.argv[1]).resolve()
tests = Path(__file__).resolve().parent.parent
# These also take a List<T>, which can be.
TAKES_LIST = {"AppendsList"}

for name, specs in (("immutable-collections", 180), ("immutable-collections-fsharp", 16)):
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
    # These types can't be subclassed, so nothing about them is assumed.
    for check in checks:
        if (check["assumptions"] or check["status"] == "conditional") and check["method"] not in TAKES_LIST:
            sys.exit(f"{name}: unexpected assumptions for {check['method']}: {check['assumptions']}")
    print(f"ok   {name}: {len(checks)} checks at both widths")
