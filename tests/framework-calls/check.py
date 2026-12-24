#!/usr/bin/env python3
"""Compare the prover's rules for framework calls with the running .NET.

Usage: check.py <work directory> [seed] [cases]
"""
import json
import subprocess
import sys
from pathlib import Path

work = Path(sys.argv[1]).resolve()
seed, cases = (sys.argv[2:] + ["1", "200"][len(sys.argv) - 2:])[:2]
tool = work / "tool/DotNetProve.dll"
out = work / "framework-calls"
out.mkdir(exist_ok=True)
here = Path(__file__).resolve().parent


def build(project, target, *options):
    subprocess.run(["dotnet", "build", project, "-c", "Release", "-o", out / target, "-v:q", "-nologo", *options], check=True)


build(here / "generator", "generator")
subprocess.run(["dotnet", out / "generator/Generator.dll", seed, cases, out / "Cases.cs"], check=True)
build(here / "Specs.csproj", "specs", f"-p:Cases={out / 'Cases.cs'}")
run = subprocess.run(["dotnet", tool, out / "specs/Specs.dll", "--widths", "64", "--report", "json"], capture_output=True, text=True)
if not run.stdout.startswith("{"):
    sys.exit(f"no report (exit {run.returncode})\n{run.stdout}{run.stderr}")
report = json.loads(run.stdout)
wrong = [c for c in report["checks"] if not c["expectationMet"]]
for check in wrong[:20]:
    print(check["method"], check["message"])
expected = 2 * int(cases) + 3 + 2 * 7  # character predicates and year boundaries
if wrong or len(report["checks"]) != expected or run.returncode:
    sys.exit(f"{len(wrong)} of {len(report['checks'])} framework answers differ from .NET (expected {expected} checks, seed {seed})\n{run.stderr}")
print(f"ok   framework calls agree with .NET on {expected} generated specs")
