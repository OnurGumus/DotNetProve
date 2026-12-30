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

# Compile against CoreLib directly so the unsigned System.Memory can be
# referenced under its own alias alongside the real BitConverter.
sdk = subprocess.check_output(["dotnet", "--list-sdks"], text=True).splitlines()[-1]
version, folder = sdk.rstrip("]").split(" [")
csc = Path(folder) / version / "Roslyn/bincore/csc.dll"
runtimes = subprocess.check_output(["dotnet", "--list-runtimes"], text=True).splitlines()
runtime = next(line for line in reversed(runtimes) if line.startswith("Microsoft.NETCore.App "))
version, folder = runtime.split(" ", 1)[1].rstrip("]").split(" [")
core = Path(folder) / version / "System.Private.CoreLib.dll"
caller = out / "Caller.dll"
compile_bits = ["dotnet", csc, "-nologo", "-noconfig", "-nostdlib", "-target:library", "-optimize+",
                "-nullable:enable", "-define:CONTRACTS_FULL", f"-r:{core}",
                here / "BitConverter.cs", here.parents[1] / "annotations/Prove.cs"]


def check_bits(target, expected, *options):
    result = subprocess.run(["dotnet", tool, target, "--corelib", core, "--no-neighbours", *options,
                             "--widths", "32,64", "--report", "json"], capture_output=True, text=True)
    if not result.stdout.startswith("{"):
        sys.exit(result.stdout + result.stderr)
    checks = json.loads(result.stdout)["checks"]
    actual = {(c["method"], c["width"]): c["message"] if c["status"] == "skipped" else c["status"]
              for c in checks}
    want = {(name, width): status for name, status in expected.items() for width in (32, 64)}
    exit_code = 0 if all(status == "proved" for status in expected.values()) else 1
    if actual != want or len(checks) != len(want) or result.returncode != exit_code:
        sys.exit(f"Expected {want}, got {actual} (exit {result.returncode})\n{result.stderr}")


# An unsigned facade name cannot establish framework identity. A call
# through the actual CoreLib reference must still use the framework model.
missing = "skipped: a call to System.BitConverter::SingleToInt32Bits(Single)Int32, not in the assemblies given"
for name in ("System.Memory", "System.Runtime"):
    library = out / f"{name}.dll"
    subprocess.run([*compile_bits, "-define:LOCAL", f"-out:{library}"], check=True)
    subprocess.run([*compile_bits, f"-r:Other={library}", f"-out:{caller}"], check=True)
    check_bits(library, {"LocalBody": "proved"})
    check_bits(caller, {"Framework": "proved", "External": missing, "Predicate": missing})
    check_bits(caller, {"Framework": "proved", "External": "refuted", "Predicate": "proved"}, "--ref", library)
    subprocess.run([*compile_bits, "-define:LOCAL,WRITES", f"-out:{library}"], check=True)
    check_bits(caller, {"Predicate": "skipped: a Contract.ForAll whose lambda writes memory"},
               "--ref", library, "--only", "Predicate")
print("ok   BitConverter calls and predicate writes follow the referenced assembly")
