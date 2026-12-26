"""Reproduce a missed first pivot without editing the submission or its spec."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
project = here.parents[2] / "src/DotNetProve"
tool = project / "bin/Release/net10.0/DotNetProve.dll"
subprocess.run(["dotnet", "build", project, "-c", "Release", "-v", "quiet"], check=True)

# A temporary project below obj inherits the example's build settings and
# stays out of both the submission and the list of standalone examples.
(here / "obj").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=here / "obj") as folder:
    copy = Path(folder)
    for name in ("Proof.cs", "PivotIndex.csproj"):
        shutil.copy(here / name, copy)
    source = (here / "Solution.cs").read_text()
    if source.count("if (left == right)") != 1:
        raise SystemExit("Expected one balance test.")
    (copy / "Solution.cs").write_text(source.replace("if (left == right)", "if (left == right && i != 0)"))
    (copy / "Program.cs").write_text("""
var solution = new Solution();
if (solution.PivotIndex([0]) != -1 || solution.PivotIndex([0, 0]) != 1)
    throw new Exception("The mutation did not reproduce both missed pivots.");
""")
    subprocess.run(["dotnet", "run", "--project", copy, "-c", "Release"], check=True)
    subprocess.run(["dotnet", "build", copy, "-c", "Proof", "-v", "quiet"], check=True)
    run = subprocess.run(["dotnet", tool, copy / "bin/Proof/net10.0/PivotIndex.dll",
                          "--widths", "32,64", "--timeout", "4", "--report", "json",
                          "--z3", os.getenv("Z3", "z3")], text=True, stdout=subprocess.PIPE)
    report = json.loads(run.stdout)
    checks = report["checks"]
    if (run.returncode != 1 or report.get("error") or len(checks) != 2 or
            {c["width"] for c in checks} != {32, 64} or
            any(c["method"] != "FirstPivot" or c["status"] != "refuted" or
                "returns false" not in c["message"] or "under invariant" in c["message"]
                for c in checks)):
        raise SystemExit(run.stdout)
    for check in checks:
        print(f'{check["width"]} bits — {check["message"]}')
