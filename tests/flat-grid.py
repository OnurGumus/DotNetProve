"""Check each flat visited-array access independently against the islands sample."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
solution = (root / "examples/algorithms/NumberOfIslands/Solution.cs").read_text()
cases = {"Wide": solution, "Tall": solution}

# Each coordinate pair is read once and marked once. Mutate just one occurrence
# so accepting the correct address elsewhere cannot hide a bad load or store.
for site, row, col in [("Seed", "r", "c"), ("Neighbour", "nr", "nc")]:
    address = f"visited[{row} * cols + {col}]"
    for access, suffix in [("Read", ")"), ("Write", " = true")]:
        target = address + suffix
        if solution.count(target) != 1:
            sys.exit(f"Expected one {site} {access} in the sample: {target}")
        for error, index in [("Stride", f"{row} * rows + {col}"),
                             ("Row", f"{col} * cols + {col}"),
                             ("Column", f"{row} * cols + {row}")]:
            cases[site + access + error] = solution.replace(target, f"visited[{index}]" + suffix)

with tempfile.TemporaryDirectory() as tmp:
    project = Path(tmp)
    shutil.copy(root / "annotations/Prove.cs", project)
    (project / "Grid.csproj").write_text("""<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net10.0</TargetFramework>
    <ImplicitUsings>enable</ImplicitUsings>
    <Nullable>enable</Nullable>
  </PropertyGroup>
</Project>""")
    for name, body in cases.items():
        rows, cols = (7, 2) if name == "Tall" else (2, 7)
        (project / f"{name}.cs").write_text(f"""namespace {name};
{body}
static class Spec
{{
    [Prove, NoThrow, NoOverflow]
    static bool {name}(char[][] grid)
    {{
        Prove.Assume(Prove.BinaryGrid(grid, {rows}, {cols}));
        int expected = Prove.Components4(grid, '1');
        return new Solution().NumIslands(grid) == expected;
    }}
}}
""")
    subprocess.run(["dotnet", "build", project, "-c", "Release", "-o", project / "out", "-v:q"], check=True)
    run = subprocess.run(["dotnet", sys.argv[1], project / "out/Grid.dll", "--widths", "32,64",
                          "--report", "json"], stdout=subprocess.PIPE, text=True)

report = json.loads(run.stdout)
pending = {(name, width) for name in cases for width in (32, 64)}
for check in report["checks"]:
    name, width = check["method"], check["width"]
    pending.remove((name, width))
    if name in ("Wide", "Tall"):
        if check["status"] != "proved":
            sys.exit(check)
    elif check["status"] != "skipped" or "unsupported grid traversal" not in check["message"]:
        sys.exit(check)
if pending or report["error"] or run.returncode != 1:
    sys.exit(f"Missing {pending}, error {report['error']}, exit {run.returncode}")
print("ok   flat grid traversal and malformed seed and neighbour indices at both widths")
