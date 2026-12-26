"""Check neighbour choices and each flat visited-array access against the islands sample."""
from dataclasses import dataclass
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
solution = (root / "examples/algorithms/NumberOfIslands/Solution.cs").read_text()


@dataclass
class Case:
    body: str = solution
    adjacency: str = "Adjacency.Orthogonal"
    claim: str = "== expected"
    verdict: str = "proved"
    selection: str = "Prove.Cells(grid, '1')"


cases = {"Wide": Case(), "Tall": Case()}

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
            mutant = solution.replace(target, f"visited[{index}]" + suffix)
            cases[site + access + error] = Case(mutant, verdict="unsupported grid traversal")

# Keep the implementation and the stated adjacency independent. On a 2x7 grid,
# alternate columns of one row attain four isolated cells with eight-way steps.
diagonal = solution.replace("(0, 1) };", "(0, 1), (1, 1), (1, -1), (-1, 1), (-1, -1) };")
assert diagonal != solution
cases.update({
    "Eight": Case(diagonal, "Adjacency.EightWay"),
    "EightBound": Case(diagonal, "Adjacency.EightWay", "<= 4"),
    "EightTight": Case(diagonal, "Adjacency.EightWay", "<= 3", "refuted"),
    "FourTight": Case(claim="<= 6", verdict="refuted"),
    "MissingCorners": Case(adjacency="Adjacency.EightWay", verdict="exactly the 8"),
    "ExtraCorners": Case(diagonal, verdict="exactly the 4"),
    "Unknown": Case(adjacency="(Adjacency)2", verdict="expected Adjacency"),
    "InvalidValue": Case(selection="Prove.Cells(grid, '2')", verdict="select cells once"),
    "MissingSelection": Case(selection="(Prove.CellSet)null!", verdict="a grid marker outside"),
    "RepeatedCount": Case(claim="== Prove.ComponentCount(cells, Adjacency.EightWay)",
                          verdict="query the component count only once"),
    "Water": Case(solution.replace("'1'", "'0'"), selection="Prove.Cells(grid, '0')"),
})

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
    for name, case in cases.items():
        rows, cols = (7, 2) if name == "Tall" else (2, 7)
        (project / f"{name}.cs").write_text(f"""namespace {name};
{case.body}
static class Spec
{{
    [Prove, NoThrow, NoOverflow]
    static bool {name}(char[][] grid)
    {{
        Prove.Assume(Prove.BinaryGrid(grid, {rows}, {cols}));
        var cells = {case.selection};
        int expected = Prove.ComponentCount(cells, {case.adjacency});
        return new Solution().NumIslands(grid) {case.claim};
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
    expected = cases[name].verdict
    if expected in ("proved", "refuted"):
        if check["status"] != expected:
            sys.exit(check)
    elif check["status"] != "skipped" or expected not in check["message"]:
        sys.exit(check)
if pending or report["error"] or run.returncode != 1:
    sys.exit(f"Missing {pending}, error {report['error']}, exit {run.returncode}")
print("ok   grid adjacency, component bounds and flat visited indices at both widths")
