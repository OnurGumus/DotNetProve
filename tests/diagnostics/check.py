"""Check early CLI errors and portable PDB remapping in a separate build."""
import os
from pathlib import Path
import subprocess
import sys

tool, specs, work = (Path(a).resolve() for a in sys.argv[1:])
root = Path(__file__).resolve().parents[2]
prefix = "prove: error PROVE002: "


def invoke(*args, report="", cwd=root):
    return subprocess.run(["dotnet", tool, *args], capture_output=True, text=True,
                          cwd=cwd, env=dict(os.environ, PROVE_REPORT=report))


for args, mode, message in [
    (["missing.dll"], "", "no file"),
    ([specs, "--widths", "24", "--report", "msbuild"], "", "a native int width"),
    ([specs, "--report", "wrong"], "msbuild", "--report is"),
    ([specs, "--report", "msbuild"], "wrong", "PROVE_REPORT is"),
    ([specs, "--z3", str(work / "missing-z3")], "msbuild", "z3 not found"),
]:
    result = invoke(*args, report=mode)
    assert result.returncode == 2 and result.stderr.startswith(prefix + message), result
    assert result.stderr.count(prefix) == 1, result

mapped = work / "mapped"
subprocess.run(["dotnet", "build", root / "tests/diagnostics", "-c", "Release", "-v", "quiet",
                "-o", mapped, "--no-incremental", f"-p:PathMap={root}=/_"], check=True)
# From an unrelated directory, even a matching file name is insufficient.
unrelated = work / "elsewhere"
unrelated.mkdir(exist_ok=True)
(unrelated / "Failures.cs").write_text("// stale source")
args = (mapped / "Specs.dll", "--only", "Wrong", "--report", "msbuild")
result = invoke(*args, cwd=unrelated)
assert result.returncode == 1 and "/_/tests/diagnostics/Failures.cs(57,9): error PROVE001:" in result.stdout, result
result = invoke(*args)
source = root / "tests/diagnostics/Failures.cs"
assert result.returncode == 1 and f"{source}(57,9): error PROVE001:" in result.stdout, result

# A path recorded in the PDB may resolve to a stale build elsewhere.
mirror = work / "mirror"
stale = mirror / "tests/diagnostics/Failures.cs"
stale.parent.mkdir(parents=True, exist_ok=True)
stale.write_text("// wrong version")
subprocess.run(["dotnet", "build", root / "tests/diagnostics", "-c", "Release", "-v", "quiet",
                "-o", mapped, "--no-incremental", f"-p:PathMap={root}={mirror}"], check=True)
result = invoke(*args)
assert result.returncode == 1 and f"{source}(57,9): error PROVE001:" in result.stdout, result
