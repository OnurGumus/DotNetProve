"""Check a zero03 application against a proof-only ZeroCSharp.Data assembly."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
root = here.parents[2]
tool = root / "src/DotNetProve"
packages = Path(os.environ.get("NUGET_PACKAGES", Path.home() / ".nuget/packages")).resolve()
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("version", help="Installed ZeroCSharp.Sdk and ZeroCSharp.Data version")
version = parser.parse_args().version.lower()
core = packages / "zerocsharp.sdk" / version / "payload/ref/System.Private.CoreLib.dll"
data = packages / "zerocsharp.data" / version / "lib/zero03/ZeroCSharp.Data.dll"
for dll in (core, data):
    if not dll.exists():
        sys.exit(f"Missing {dll}. Pass the installed zero03 SDK and Data version as an argument.")

sdk = subprocess.check_output(["dotnet", "--version"], text=True).strip()
installed = subprocess.check_output(["dotnet", "--list-sdks"], text=True).splitlines()
sdk_dir = next((line[len(sdk) + 2:-1] for line in installed if line.startswith(sdk + " [")), None)
if not sdk_dir:
    sys.exit(f"Cannot find SDK {sdk} in dotnet --list-sdks")
csc = Path(sdk_dir) / sdk / "Roslyn/bincore/csc.dll"
subprocess.run(["dotnet", "build", tool, "-c", "Release", "-v:q", "-p:NuGetAudit=false"], check=True)


def compile_il(source, output, *references):
    subprocess.run(["dotnet", csc, "-nologo", "-noconfig", "-nostdlib", "-optimize+", "-target:library",
                    f"-out:{output}", f"-r:{core}", *(f"-r:{r}" for r in references), here / source], check=True)


with tempfile.TemporaryDirectory() as folder:
    app = Path(folder) / "App.dll"
    model = Path(folder) / "ZeroCSharp.Data.dll"
    specs = Path(folder) / "Specs.dll"
    compile_il("App.cs", app, data)
    compile_il("Model.cs", model)
    compile_il("Specs.cs", specs, model, app)
    result = subprocess.run(["dotnet", tool / "bin/Release/net10.0/DotNetProve.dll", specs,
                             "--corelib", core, "--no-neighbours", "--ref", app, "--ref", data,
                             "--shim", f"ZeroCSharp.Data={model}",
                             "--widths", "16,32,64", "--report", "json"], text=True, stdout=subprocess.PIPE,
                            timeout=180)
    if result.returncode != 1 or not result.stdout:
        sys.exit(f"Expected a counterexample, got exit {result.returncode}\n{result.stdout}")
    report = json.loads(result.stdout)
    expected = {"Exact": "conditional", "TooEager": "refuted", "MissingOrder": "refuted"}
    wanted = {(name, w): status for name, status in expected.items() for w in (16, 32, 64)}
    checks = report["checks"]
    actual = {(c["method"], c["width"]): c["status"] for c in checks}
    if report["error"] or len(checks) != len(wanted) or actual != wanted:
        sys.exit(result.stdout)
    print(f"ZeroCore {version}, assuming the ZeroCSharp.Data model")
    for c in checks:
        print(f"{c['method']} ({c['width']})  {c['message']}")
        if c["status"] == "refuted" and not any(
            p["answer"] == "sat" and p["message"].startswith("returns false")
            for p in c["problems"]
        ):
            sys.exit(f"Missing policy counterexample for {c['method']}")
