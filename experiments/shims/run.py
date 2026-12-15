"""Compare the same application IL with EF Core and a proof-only model."""
import json
import os
from pathlib import Path
import platform
import subprocess

here = Path(__file__).resolve().parent
root = here.parents[1]
tool = root / "src/DotNetProve"
out = Path("bin/Release/net10.0")
specs = here / "Specs" / out / "Specs.dll"
model = here / "Model" / out / "Model.dll"

system = {"Darwin": "osx", "Linux": "linux", "Windows": "win"}[platform.system()]
arch = "arm64" if platform.machine().lower() in ("arm64", "aarch64") else "x64"
solver = root / "z3" / f"{system}-{arch}" / ("z3.exe" if system == "win" else "z3")
if solver.exists():
    os.environ.setdefault("Z3", str(solver))

for project in (tool, here / "Specs", here / "Model"):
    subprocess.run(["dotnet", "build", project, "-c", "Release", "-v:q", "-p:NuGetAudit=false"], check=True)


def check(label, expected, *options):
    result = subprocess.run(
        ["dotnet", tool / out / "DotNetProve.dll", specs, *options,
         "--widths", "32,64", "--report", "json"],
        capture_output=True, text=True, timeout=180)
    # Both runs exit 1, first for unsupported code, then for a real counterexample.
    if result.returncode != 1 or not result.stdout:
        raise RuntimeError(result.stderr + result.stdout)
    report = json.loads(result.stdout)
    if options and report["shims"] != [{"assembly": "Microsoft.EntityFrameworkCore",
                                        "version": "10.0.12.0", "model": str(model)}]:
        raise RuntimeError(result.stdout)
    checks = report["checks"]
    wanted = {(method, width): status for method, status in expected.items() for width in (32, 64)}
    actual = {(c["method"], c["width"]): c["status"] for c in checks}
    if report["error"] or len(checks) != len(wanted) or actual != wanted:
        raise RuntimeError(result.stdout)
    for c in checks:
        print(f"{label}  {c['method']} ({c['width']})  {c['message']}", flush=True)
        if c["status"] == "skipped" and "field _sets of Microsoft.EntityFrameworkCore.DbContext" not in c["message"]:
            raise RuntimeError("Unexpected skip")
        if c["status"] == "refuted" and not any(
            p["answer"] == "sat" and p["message"].startswith("returns false")
            and "authorized = false" in (p["counterexample"] or [])
            for p in c["problems"]
        ):
            raise RuntimeError("Missing unauthorized save witness")


expected = {"SavePolicy": "conditional", "ResultOnly": "conditional", "LateAuthorization": "refuted"}
check("EF Core", dict.fromkeys(expected, "skipped"))
check("Model", expected, "--shim", f"Microsoft.EntityFrameworkCore={model}")
subprocess.run(["dotnet", specs], check=True)
