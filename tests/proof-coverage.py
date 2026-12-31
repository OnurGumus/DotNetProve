"""Exercise coverage, exclusions and CI exit codes on real portable PDBs."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

tool = Path(sys.argv[1]).resolve()
markers = Path(__file__).resolve().parents[1] / "annotations"


def run(*args, code=0, cwd=None):
    result = subprocess.run(["dotnet", tool, dll, *args], text=True, capture_output=True, timeout=60, cwd=cwd)
    assert result.returncode == code, (args, result.returncode, result.stdout, result.stderr)
    return result.stdout


def report(*args, code=0, cwd=None):
    data = json.loads(run("--report", "json", *args, code=code, cwd=cwd))
    assert data["expectationsMet"] == (code == 0), data
    return data


def build(folder, language, source, *, path_map=False, reference=None, legacy=False):
    folder.mkdir(exist_ok=True)
    project = folder / (("Specs." if reference else "Sample.") + language + "proj")
    marker_file, source_file = ("Prove.fs", "Specs.fs") if legacy else (f"Markers.{language}", f"Prove.{language}")
    project.write_text(f"""<Project Sdk="Microsoft.NET.Sdk">
<PropertyGroup>
  <TargetFramework>net10.0</TargetFramework>
  <EnableDefaultCompileItems>false</EnableDefaultCompileItems>
  {"<PathMap>$(MSBuildProjectDirectory)=/_/</PathMap>" if path_map else ""}
  <DefineConstants>$(DefineConstants);CONTRACTS_FULL</DefineConstants>
</PropertyGroup>
<ItemGroup>
  <Compile Include="{marker_file}" />
  <Compile Include="{source_file}" />
  <Compile Include="Other.cs" Condition="Exists('Other.cs')" />
  {f'<ProjectReference Include="{reference}" />' if reference else ""}
</ItemGroup></Project>""")
    marker = (markers / ("Prove." + language)).read_bytes()
    if legacy:
        # Change the checksum while keeping the generator header and the
        # F# local functions compiled into <StartupCode$...>.$Prove.
        marker += b"\n// Older annotations package\n"
    (folder / marker_file).write_bytes(marker)
    (folder / source_file).write_text(source)
    subprocess.run(["dotnet", "build", project, "-c", "Release", "--disable-build-servers",
                    "-p:NuGetAudit=false", "-v:q"], check=True, timeout=90)
    return folder / "bin/Release/net10.0" / (project.stem + ".dll")


with tempfile.TemporaryDirectory() as work:
    root = Path(work).resolve()
    # The guarantee belongs to the caller, even when only the helper is measured.
    helper = "public static class Helper { public static int Keep(int n) => n; }"
    spec = """using System.Diagnostics.Contracts;
[System.Diagnostics.CodeAnalysis.ExcludeFromCodeCoverage]
public static class Specs {
    public static int Check(int n) {
        Contract.Ensures(Contract.Result<int>() == n);
        return Helper.Keep(n);
    }
}
"""
    for separate in (False, True):
        if separate:
            build(root / "helper", "cs", helper)
            dll = build(root / "specs", "cs", spec, reference=root / "helper/Sample.csproj")
        else:
            dll = build(root / "excluded", "cs", spec + helper)
        data = report("--coverage-assembly", "Sample", "--widths", "32,64")
        row, = data["lineCoverage"]["summary"]["methods"]
        assert row["metric"]["method"].startswith("Helper::Keep(") and row["guarantees"] == {"Ensures": 1}, row

    dll = build(root / "cs", "cs", """using System.Diagnostics.Contracts;
using System.Diagnostics.CodeAnalysis;
public static class Pricing {
    public static int Discount(int n) {
        if (n >= 1000)
            return n / 5;
        if (n >= 500)
            return n / 10;
        return 0;
    }
    [ExcludeFromCodeCoverage] public static int Cache { get; set; }
    [ExcludeFromCodeCoverage] public static System.Func<int> Lambda() => () => 42;
    [ExcludeFromCodeCoverage] public static async System.Threading.Tasks.Task<int> Wait() {
        await System.Threading.Tasks.Task.Yield();
        return 42;
    }
}
[ExcludeFromCodeCoverage] class Specs {
    [Prove] static bool Premium(int n) {
        Prove.Assume(n >= 1000);
        return Pricing.Discount(n) == n / 5;
    }
    class Nested { public int Hidden() => 0; }
}
static class Identity {
    public static int Keep(int n) {
        Contract.Requires(n >= 0);
        Contract.Ensures(Contract.Result<int>() == n);
        return n;
    }
}
""")
    assert "lineCoverage" not in report()
    text = run("--coverage")
    assert "Pricing::Discount" in text and "40.00%" in text and "Total" in text, text
    data = report("--widths", "32,64", "--min-line-coverage", "40", "--max-crap", "4.944")
    assert {c["method"] for c in data["checks"]} == {"Premium", "Keep"}, data
    coverage = data["lineCoverage"]
    source, = coverage["files"]
    assert source["proved"] == [5, 6, 29] and source["unknown"] == [7, 8, 9], source
    summary = coverage["summary"]
    assert (summary["covered"], summary["lines"], summary["lineCoverage"]) == (3, 6, 50), summary
    identity, pricing = summary["modules"]
    assert identity["name"] == "Identity" and identity["worstMethod"]["crap"] == 1, identity
    assert pricing["name"] == "Pricing" and pricing["lineCoverage"] == 40, pricing
    assert pricing["worstMethod"] == dict(method="Pricing::Discount(Int32)Int32",
        covered=2, lines=5, complexity=3, crap=4.944, conditional=0, bounded=0), pricing
    assert summary["branches"] == dict(covered=1, total=4, percent=25), summary
    by_name = {m["metric"]["method"]: m for m in summary["methods"]}
    discount = by_name[pricing["worstMethod"]["method"]]
    assert discount["guarantees"] == {"Prove": 2}, discount
    assert by_name[identity["worstMethod"]["method"]]["guarantees"] == {"Ensures": 1}
    assert len(discount["outcomes"]) == 4 and sum(o["covered"] for o in discount["outcomes"]) == 1
    assert coverage["targets"][0]["method"] == discount["metric"]["method"]
    report("--min-branch-coverage", "25")
    report("--min-branch-coverage", "25.01", code=1)
    combined = report("--with-mutations", code=1)["lineCoverage"]
    assert combined["mutationAnalysis"]["counts"]["survived"] > 0, combined
    assert combined["targets"][0]["reasons"][0].endswith("surviving mutations")
    mutation = next(m for m in combined["summary"]["methods"] if m["metric"]["method"].startswith("Pricing::"))
    assert 0 < mutation["mutations"]["percent"] < 100, mutation
    # Compare against full precision and fail one weak module even when the total passes.
    for args in [("--min-line-coverage", "40.001"), ("--max-crap", "4.9439")]:
        data = report(*args, code=1)
        assert all(c["status"] == "proved" for c in data["checks"]), data
        violation, = data["lineCoverage"]["summary"]["violations"]
        assert "Pricing" in violation, violation
    assert "error PROVE014" in run("--report", "msbuild", "--max-crap", "4", code=1)
    for args in [("--min-line-coverage", "101"), ("--max-crap", "-1"), ("--max-crap", "NaN"),
                 ("--min-line-coverage", "0", "--mutate"), ("--coverage", "--suggest")]:
        run(*args, code=2)
    # An unchanged baseline passes despite existing gaps. A new uncovered
    # branch fails both the baseline and changed-line gates.
    folder = root / "cs"
    path = folder / "Prove.cs"
    original = path.read_text()
    baseline = root / "baseline.json"
    run("--save-baseline", baseline)
    run("--baseline", baseline, "--fail-on-regression")
    run("--baseline", baseline, "--widths", "32,64", code=2)
    run("--fail-on-regression", code=2)
    for args in [["init", "-q"], ["add", "Prove.cs", "Markers.cs"],
                 ["-c", "user.name=Tests", "-c", "user.email=test@example.invalid",
                  "-c", "commit.gpgSign=false", "commit", "-qm", "original"]]:
        subprocess.run(["git", *args], cwd=folder, check=True)
    assert report("--diff", "HEAD", "--min-line-coverage", "100", cwd=folder)["lineCoverage"]["summary"]["changedLines"]["total"] == 0
    changed = original.replace("        return 0;", "        if (n > 100)\n            return n / 20;\n        return 0;")
    path.write_text(changed)
    run("--diff", "HEAD", code=2, cwd=folder)  # stale PDB
    dll = build(folder, "cs", changed)
    delta = report("--diff", "HEAD", "--min-line-coverage", "90", cwd=folder, code=1)
    assert delta["lineCoverage"]["summary"]["changedLines"] == dict(covered=0, total=2, percent=0), delta
    assert delta["lineCoverage"]["summary"]["changedBranches"]["total"] == 2, delta
    comparison = report("--baseline", baseline)["lineCoverage"]["summary"]
    assert len(comparison["regressions"]) == 3 and not comparison["violations"], comparison
    before = baseline.read_bytes()
    run("--baseline", baseline, "--fail-on-regression", "--save-baseline", baseline, code=1)
    assert before == baseline.read_bytes()
    dll = build(folder, "cs", original.replace("return n / 5;", "return n / 5; // covered edit"))
    delta = report("--diff", "HEAD", "--min-line-coverage", "100", cwd=folder)
    assert delta["lineCoverage"]["summary"]["changedLines"]["covered"] == 1
    pdb = dll.with_suffix(".pdb")
    pdb.rename(pdb.with_suffix(".hidden"))
    assert not report("--coverage")["lineCoverage"]["available"]
    assert report("--min-line-coverage", "0", code=1)["lineCoverage"]["summary"]["violations"]

    # One matching document must not hide a second, stale PathMap document.
    other = folder / "Other.cs"
    other.write_text("public static class Other { public static int Add(int n) => n + 1; }")
    dll = build(folder, "cs", original, path_map=True)
    other.write_text(other.read_text().replace("+ 1", "+ 2"))
    run("--diff", "HEAD", "--min-line-coverage", "100", cwd=folder, code=2)
    dll = build(folder, "cs", original, path_map=True)
    delta = report("--diff", "HEAD", "--min-line-coverage", "100", cwd=folder, code=1)
    assert delta["lineCoverage"]["summary"]["changedLines"] == dict(covered=0, total=1, percent=0), delta

    # A recursive local function refers to itself. An async lambda is created
    # by MoveNext, not by the method carrying the exclusion.
    dll = build(root / "tasks", "cs", """using System.Diagnostics.CodeAnalysis;
using System.Threading.Tasks;
public static class Tasks {
    [ExcludeFromCodeCoverage]
    public static int Fib(int n) {
        static int Step(int k) => k <= 1 ? k : Step(k - 1) + Step(k - 2);
        return Step(n);
    }
    [ExcludeFromCodeCoverage]
    public static async Task<int> HiddenAsync(int n) {
        System.Func<int> value = () => n + 1;
        await Task.Yield();
        return value();
    }
    public static int Twice(int n) => 2 * n;
    [Prove] public static async Task<bool> AsyncProof(int n) {
        await Task.Yield();
        return Twice(n) == n + n;
    }
    [Prove] public static async Task<bool> Branch(int n) {
        await Task.Yield();
        if (n == 0)
            return Twice(n) == 0;
        await Task.Yield();
        return n != 0;
    }
}""")
    data = report("--widths", "32,64", "--min-line-coverage", "100", "--min-branch-coverage", "100", "--max-crap", "2")
    assert {(c["method"], c["width"], c["status"]) for c in data["checks"]} == {
        (name, width, "proved") for name in ("AsyncProof", "Branch") for width in (32, 64)}, data
    summary = data["lineCoverage"]["summary"]
    module, = summary["modules"]
    assert module["name"] == "Tasks" and module["branches"] == dict(covered=2, total=2, percent=100), module
    rows = {m["metric"]["method"].split("(")[0]: m for m in summary["methods"]}
    assert set(rows) == {"Tasks::AsyncProof", "Tasks::Branch", "Tasks::Twice"}, rows
    assert rows["Tasks::AsyncProof"]["metric"]["complexity"] == 1 and rows["Tasks::Branch"]["metric"]["complexity"] == 2
    assert rows["Tasks::Twice"]["guarantees"] == {"Prove": 1}
    only = report("--only", "AsyncProof", "--coverage")["lineCoverage"]["files"][0]
    assert 17 in only["proved"] and 23 in only["unknown"], only

    # Only the accepted retry may supply caller evidence for a helper body.
    dll = build(root / "retry", "cs", """using System.Diagnostics.Contracts;
public static class Retry {
    public static int Guarded(int n) {
        Contract.Requires(n > 0);
        return n * 3;
    }
    [Prove] public static bool Checks(int n) {
        Prove.Assume(n > 0);
        return Guarded(n) == n * 3;
    }
}""")
    before = report("--only", "Checks", "--coverage", code=1)
    assert not any(before["checks"][e["check"]]["method"] == "Checks"
                   for e in before["lineCoverage"]["files"][0]["evidence"] if 5 in e["lines"]), before
    retry = report("--only", "Checks", "--widths", "32,64", "--use-bodies", "--min-line-coverage", "100")
    assert all(c["usedBodies"] and c["status"] == "proved" for c in retry["checks"]), retry
    assert retry["lineCoverage"]["files"][0]["proved"] == [5, 9], retry

    dll = build(root / "decisions", "cs", """public static class Choices {
    public static int Choose(int n) => n > 0 ? n + 1 : n - 1;
    [Prove] static bool Positive(int n) {
        Prove.Assume(n > 0);
        return Choose(n) == n + 1;
    }
    [NoThrow, NoOverflow] public static int Half(int x) => x / 2;
    public static int Classify(int n) {
        switch (n) {
            case 0: case 2: return 7;
            case 1: return 42;
            case 3: return 5;
            case 4: return 12;
            case 5: return 100;
            default: return 0;
        }
    }
    [Prove] static bool First() => Classify(0) == 7;
}""")
    result = report("--coverage")["lineCoverage"]
    by_name = {m["metric"]["method"].split("::")[1].split("(")[0]: m for m in result["summary"]["methods"]}
    assert by_name["Choose"]["metric"]["covered"] == by_name["Choose"]["metric"]["lines"] == 1, by_name
    assert by_name["Choose"]["branches"] == dict(covered=1, total=2, percent=50), by_name
    assert by_name["Classify"]["branches"]["total"] == 6, by_name
    assert by_name["Classify"]["branches"]["covered"] == 1, by_name
    assert by_name["Half"]["guarantees"] == {"NoOverflow": 1, "NoThrow": 1}, by_name
    choice, = (t for t in result["targets"] if "::Choose(" in t["method"])
    assert len(choice["uncoveredBranches"]) == 1 and choice["gaps"] == [], choice

    dll = build(root / "fs", "fs", """module Rates
open System.Diagnostics.CodeAnalysis
[<ExcludeFromCodeCoverage>]
let ignored (n:int) = n + 1
[<Prove>]
let same (n:int) = n = n
""")
    data = report("--min-line-coverage", "100", "--max-crap", "1")
    row, = data["lineCoverage"]["summary"]["modules"]
    assert row["name"] == "Rates" and row["lines"] == row["covered"] == 1, row

    # Preserve the calls in Release so the predicate has its own sequence points.
    dll = build(root / "predicates", "fs", """module Predicates
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices
open System.Text
open System.Globalization

[<MethodImpl(MethodImplOptions.NoInlining)>]
let isSeven (i: int) =
    if i = 7 then
        true
    else
        false

let range (n: int) =
    Contract.Ensures(Contract.Result<int>() > 0)
    if Seq.exists isSeven (seq { 0 .. n }) then 1 else 2

let restricted (n: int) =
    Contract.Requires(n < 7)
    Contract.Ensures(Contract.Result<int>() > 0)
    if Seq.exists isSeven (seq { 0 .. n }) then 1 else 2

let empty (n: int) =
    Contract.Requires(n < 0)
    Contract.Ensures(Contract.Result<int>() > 0)
    if Seq.exists isSeven (seq { 0 .. n }) then 1 else 2

let stops (n: int) =
    Contract.Requires(n > 7)
    Contract.Ensures(Contract.Result<int>() > 0)
    if Seq.exists isSeven (seq { 7 .. n }) then 1 else 2

[<MethodImpl(MethodImplOptions.NoInlining)>]
let private isControl (rune: Rune) =
    match Rune.GetUnicodeCategory rune with
    | UnicodeCategory.Control -> true
    | _ -> false

let categoryText (text: string) =
    Contract.Requires(not (isNull text))
    Contract.Ensures(Contract.Result<int>() > 0)
    if Seq.exists isControl (text.EnumerateRunes()) then
        1
    else
        2

let list (xs: int list) =
    Contract.Ensures(Contract.Result<int>() > 0)
    if List.exists isSeven xs then 1 else 2

let array (xs: int array) =
    Contract.Requires(not (isNull xs))
    Contract.Ensures(Contract.Result<int>() > 0)
    if Array.forall isSeven xs then 1 else 2

let direct (n: int) =
    Contract.Ensures(Contract.Result<int>() > 0)
    if isSeven n then 1 else 2

let scans (n: int) =
    Contract.Ensures(Contract.Result<int>() > 0)
    let a = Seq.exists isSeven (seq { 0 .. n })
    let b = Seq.exists isSeven (seq { 2 .. n })
    if a && b then 1 else 2

let findSecond () =
    Contract.Ensures(Contract.Result<int>() > 0)
    let rec loop xs =
        match xs with
        | [] -> false
        | x :: tail ->
            if isSeven x then true
            else loop tail
    if loop [0; 7] then 1 else 2

let seven () =
    Contract.Ensures(isSeven (Contract.Result<int>()))
    7

let requiresSeven (n: int) =
    Contract.Requires(isSeven n)
    Contract.Ensures(Contract.Result<int>() > 0)
    1

[<MethodImpl(MethodImplOptions.NoInlining)>]
let hidden (rune: Rune) =
    match Rune.GetUnicodeCategory rune with
    | UnicodeCategory.Control
    | UnicodeCategory.Format
    | UnicodeCategory.NonSpacingMark -> true
    | UnicodeCategory.SpaceSeparator -> rune.Value <> int ' '
    | _ -> false

let visible (value: string) =
    Contract.Requires(not (isNull value))
    Contract.Ensures(Contract.Result<int>() > 0)
    if Seq.exists hidden (value.EnumerateRunes()) then 1 else 2

let emptyText (value: string) =
    Contract.Requires(not (isNull value) && value.Length = 0)
    Contract.Ensures(Contract.Result<int>() > 0)
    if Seq.exists hidden (value.EnumerateRunes()) then 1 else 2
""")
    for method, expected in [("range", [9, 10, 12]), ("restricted", [9, 12]), ("empty", []), ("stops", [9, 10]),
                             ("list", [9, 10, 12]), ("array", [9, 10, 12]), ("direct", [9, 10, 12]),
                             ("seven", [9, 10]), ("requiresSeven", [])]:
        data = report("--coverage", "--only", method, "--widths", "32,64")
        assert [check["status"] for check in data["checks"]] == ["proved", "proved"], data
        lines, = data["lineCoverage"]["files"]
        assert [line for line in lines["proved"] if line <= 12] == expected, lines
        helper, = (m for m in data["lineCoverage"]["summary"]["methods"] if "::isSeven(" in m["metric"]["method"])
        assert helper["branches"]["covered"] == max(0, len(expected) - 1), helper
        assert helper["guarantees"] == ({"Ensures": len(expected)} if expected else {}), helper
    data = report("--coverage", "--only", "categoryText")
    assert [check["status"] for check in data["checks"]] == ["proved"], data
    lines, = data["lineCoverage"]["files"]
    assert lines["proved"] == [35, 36, 37, 42, 43, 45], lines

    # A single character can reach each category arm, but only if the
    # caller's guards allow it. The sample must never supply a proof.
    arms = {90, 91, 92}
    for method in ("visible", "emptyText"):
        data = report("--coverage", "--only", method, "--widths", "32,64", "--timeout", "5")
        assert [check["status"] for check in data["checks"]] == ["proved", "proved"], data
        lines, = data["lineCoverage"]["files"]
        assert arms <= set(lines["proved" if method == "visible" else "unknown"]), lines
        assert not lines["undecided"], lines

    # The first miss continues to the second element. The scan never
    # takes the empty-list exit of the recursive loop.
    data = report("--coverage", "--only", "findSecond")
    lines, = data["lineCoverage"]["files"]
    assert {9, 10, 12}.issubset(lines["proved"]) and 70 in lines["unknown"], lines

    # Process.Start can launch a script by its shebang only on POSIX.
    if os.name == "posix":
        # Force mixed responses independently of machine speed.
        solver = root / "coverage-solver"
        solver.write_text(r"""#!/usr/bin/env python3
import json, os, re, sys
from pathlib import Path
script = Path(sys.argv[1]).read_text()
if not script.startswith("(set-option :timeout "):
    os.execvp(os.environ.get("Z3", "z3"), ["z3", *sys.argv[1:]])
ids = re.findall(r'\(echo "(#\d+)"\)', script)
ms = int(script.split(")")[0].split()[-1])
with Path(__file__).with_suffix(".log").open("a") as log:
    print(json.dumps([ms, ids]), file=log)
mode = os.environ["COVERAGE_TEST"]
for i in ids:
    print(i)
    if mode in ("reject", "memory") and ms != 50:
        print("out of memory" if mode == "memory" else "sat")
        sys.exit(1)
    pending = {"#1", "#4"} if mode == "overlap" else {"#1", "#2"}
    print("unknown" if (ms == 50 and i in pending) or (mode == "mixed" and i == "#2") else "sat")
""")
        solver.chmod(0o755)

        def editor(mode, method="range"):
            log = solver.with_suffix(".log")
            log.write_text("")
            output = subprocess.check_output(["dotnet", tool, dll, "--report", "msbuild", "--only", method,
                                              "--timeout", "1", "--z3", solver], text=True, timeout=60,
                                             env=dict(os.environ, DOTNETPROVE_EDITOR="1", DOTNETPROVE_LINE_COVERAGE="1",
                                                      COVERAGE_TEST=mode))
            first, retry = map(json.loads, log.read_text().splitlines())
            assert first[0] == 50 and len(first[1]) > 2 and retry[0] == 950, (first, retry)
            badge, = [json.loads(row.removeprefix("PROVE_EDITOR ")) for row in output.splitlines()
                      if row.startswith("PROVE_EDITOR ")]
            assert badge["proved"] and badge["reached"], badge
            assert set(badge["undecidedPoints"]).isdisjoint(badge["reached"]), badge
            return retry[1], set(badge["undecidedPoints"])

        retried, open_points = editor("mixed")
        assert retried == ["#1", "#2"] and open_points, (retried, open_points)
        retried, rejected = editor("reject")
        assert retried == ["#1", "#2"] and open_points < rejected, (retried, rejected)
        assert editor("memory") == (retried, rejected)
        os.environ["COVERAGE_TEST"] = "mixed"
        try:
            data = report("--coverage", "--only", "range", "--timeout", "1", "--z3", solver)
        finally:
            del os.environ["COVERAGE_TEST"]
        lines, = data["lineCoverage"]["files"]
        assert lines["undecided"] and set(lines["undecided"]) < set(lines["unknown"] + lines["partial"]), lines
        # The second scan would revisit exactly the same helper entry.
        assert editor("overlap", "scans") == (["#1"], set())

    dll = build(root / "legacy", "fs", """module Shop
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let stock () : int = failwith "outside"

[<AssumeContract("Shop::stock")>]
let stockContract () : int =
    Contract.Ensures((Contract.Result<int>() >= 0))
    0

let reserve (wanted: int) : int =
    Contract.Requires((wanted >= 0))
    Contract.Ensures((Contract.Result<int>() <= wanted))
    let available = stock ()
    if available < wanted then
        available
    else
        wanted

let untouched (n: int) = n + 1

""", legacy=True)
    data = report("--coverage", "--widths", "32,64")
    summary = data["lineCoverage"]["summary"]
    shop, = summary["modules"]
    assert shop["name"] == "Shop", summary
    metrics = {m["metric"]["method"].split("::")[1].split("(")[0]: m["metric"] for m in summary["methods"]}
    reserve = metrics["reserve"]
    assert reserve["covered"] == 0 and reserve["conditional"] == reserve["lines"] == 4, reserve
    assert metrics["untouched"]["conditional"] == metrics["untouched"]["bounded"] == 0
    for row in (shop, summary):
        assert row["covered"] == 1 and row["conditional"] == 4 and row["bounded"] == 0, row
    text = run("--coverage")
    assert "lines 0/4 (4 conditional)" in text and "Total (4 conditional)" in text, text
    report("--min-line-coverage", "50", code=1)

    dll = build(root / "bounded", "cs", """static class Bounds {
    [Prove] static bool Small(int n) {
        Prove.UpTo(n, 4);
        return n <= 4;
    }
}""")
    summary = report("--coverage", "--widths", "32,64")["lineCoverage"]["summary"]
    for row in (summary, summary["modules"][0], summary["methods"][0]["metric"]):
        assert row["bounded"] == row["lines"] > 0 and row["conditional"] == row["covered"] == 0, row
    assert " bounded)" in run("--coverage")

    dll = build(root / "fs-task", "fs", """module Jobs
open System.Threading.Tasks
[<System.Diagnostics.CodeAnalysis.ExcludeFromCodeCoverage>]
let ignored (n:int) = task {
    do! Task.Yield()
    return n + 1
}
[<Prove>]
let check (n:int) = task {
    do! Task.Yield()
    return n + n = 2 * n
}
""")
    data = report("--widths", "32,64", "--min-line-coverage", "100", "--max-crap", "1")
    job, = data["lineCoverage"]["summary"]["methods"]
    assert job["metric"]["method"].startswith("Jobs::check(") and job["branches"]["total"] == 0, job
    assert job["metric"]["lines"] >= 2 and job["guarantees"] == {"Prove": job["metric"]["lines"]}, job

    # A loop proof covers the symbolic test, body and exit at both widths.
    # Keep the evidence conditional when the proof uses a trusted contract.
    dll = build(root / "loops", "fs", """module Loops
open System.Diagnostics.Contracts
open System.Threading.Tasks
open System.Runtime.CompilerServices

[<Prove>]
let plainLoop (n: int) =
    Contract.Requires(n >= 0)
    let mutable i = 0
    while i < n do
        Prove.Invariant(i >= 0 && i <= n)
        Prove.Decreases(int64 (n - i))
        i <- i + 1
    i = n

[<Prove>]
let taskLoop (n: int) (stop: bool) = task {
    let mutable close = false
    while n > 0 && not close do
        let! _ = Task.FromResult 1
        if stop then
            close <- true
    return n <= 0 || close
}

[<MethodImpl(MethodImplOptions.NoInlining)>]
let outside () : int = failwith "outside"

[<AssumeContract("Loops::outside")>]
let outsideContract () =
    Contract.Ensures(Contract.Result<int>() >= 0)
    0

[<MethodImpl(MethodImplOptions.NoInlining)>]
let send () : Task<int> = failwith "outside"

[<Prove>]
let conditionalLoop (n: int) (stop: bool) = task {
    let mutable close = false
    while n > 0 && not close do
        Prove.Invariant(not close || stop)
        let! _ = send ()
        if stop && outside () >= 0 then
            close <- true
    return n <= 0 || stop
}

[<Prove>]
let correctInvariant (n: int) (stop: bool) = task {
    let mutable close = false
    while n > 0 && not close do
        Prove.Invariant(not close || stop)
        let! _ = Task.FromResult 1
        if stop then
            close <- true
    return n <= 0 || stop
}

[<Prove>]
let taskBounds (n: int) = task {
    let mutable i = 0
    while i < n do
        Prove.Invariant(i >= 0 && i <= 2147483647)
        let! _ = Task.FromResult 1
        i <- i + 1
    return i >= n
}

// Each marker splits the path, but evaluation rejoins before the next one.
[<Prove>]
let manyInvariants (n: int) (stop: bool) = task {
    let mutable close = false
    while n > 0 && not close do
""" + "".join(f"        Prove.Invariant(n <> {k} || n = {k})\n" for k in range(12)) + """        Prove.Invariant(not close || stop)
        let! _ = Task.FromResult 1
        if stop then close <- true
    return n <= 0 || stop
}

[<MethodImpl(MethodImplOptions.NoInlining)>]
let share (cell: bool ref) : Task<int> = failwith "outside"

[<Prove>]
let sharedCell (stop: bool) = task {
    let close = ref false
    while not close.contents do
        Prove.Invariant(not close.contents || stop)
        let! _ = share close
        if stop then close.contents <- true
    return stop
}

[<Prove>]
let brokenInvariant (n: int) (stop: bool) = task {
    let mutable close = false
    while n > 0 && not close do
        Prove.Invariant(not close || stop)
        let! _ = Task.FromResult 1
        close <- true
    return n <= 0 || stop
}
""")
    data = report("--coverage", "--widths", "32,64", code=1)
    rows = {m["metric"]["method"].split("(")[0]: m for m in data["lineCoverage"]["summary"]["methods"]}
    many = [c for c in data["checks"] if c["method"] == "manyInvariants"]
    assert {(c["width"], c["status"]) for c in many} == {(32, "proved"), (64, "proved")}, many
    shared = [c for c in data["checks"] if c["method"] == "sharedCell"]
    assert {c["width"] for c in shared} == {32, 64}, shared
    assert all(c["status"] == "skipped" and "shared reference cell" in c["message"] for c in shared), shared
    for name in ("plainLoop", "taskBounds", "taskLoop", "correctInvariant", "conditionalLoop", "brokenInvariant"):
        checks = [c for c in data["checks"] if c["method"] == name]
        assert {c["width"] for c in checks} == {32, 64}, checks
        row = rows["Loops::" + name]
        metric = row["metric"]
        assert metric["lines"] >= 6, row
        if name == "conditionalLoop":
            assert all(c["status"] == "conditional" for c in checks), checks
            assert metric["covered"] == 0 and metric["conditional"] == metric["lines"], row
        elif name == "brokenInvariant":
            assert all(c["status"] == "refuted" and "loop invariant is not preserved" in c["message"] for c in checks), checks
            assert metric["covered"] == 0, row
        else:
            assert all(c["status"] == "proved" for c in checks), checks
            assert metric["covered"] == metric["lines"], row
            # The i < 0 shortcut violates the invariant even at an arbitrary head.
            missing = 1 if name in ("plainLoop", "taskBounds") else 0
            assert row["branches"]["covered"] == row["branches"]["total"] - missing > 0, row

    dll = build(root / "async-loops", "cs", """using System.Threading.Tasks;
class Loops {
    [Prove] static async Task<bool> Correct(int n, bool stop) {
        bool close = false;
        while (n > 0 && !close) {
            Prove.Invariant(!close || stop);
            await Task.FromResult(1);
            if (stop) close = true;
        }
        return n <= 0 || stop;
    }
    [Prove] static async Task<bool> BadEntry(int n) {
        int i = 0;
        while (i < n) {
            Prove.Invariant(i >= 0);
            Prove.Invariant(i <= n);
            await Task.FromResult(1);
            i++;
        }
        return i == n;
    }
    [Prove] static async Task<bool> BadStep(int n) {
        int i = 0;
        while (i < n) {
            Prove.Invariant(i >= 0);
            Prove.Invariant(i < 2);
            await Task.FromResult(1);
            i++;
        }
        return true;
    }
    [Prove] static async Task<bool> Unreachable(int n) {
        int i = 0;
        while (i < n) {
            Prove.Invariant(i >= 0);
            if (i < 0)
                return false;
            await Task.FromResult(1);
            i++;
        }
        return true;
    }
    [Prove] static async Task<bool> Misplaced(int n) {
        int i = 0;
        while (i < n) {
            i++;
            Prove.Invariant(i > 0);
            await Task.FromResult(1);
        }
        return true;
    }
    public int stock = 1;
    static Task Send() => throw new System.NotImplementedException();
    [Prove] async Task<bool> SharedField() {
        while (stock > 0) {
            Prove.Invariant(stock > 0);
            await Send();
        }
        return false;
    }
    [Prove] async Task<bool> Stale(bool stop) {
        bool close = false;
        while (stock > 0 && !close) {
            Prove.Invariant(!close || stop);
            await Send();
            if (stock <= 0) return false;
            if (stop) close = true;
        }
        return true;
    }
}""")
    data = report("--coverage", "--widths", "32,64", code=1)
    rows = {m["metric"]["method"].split("(")[0]: m for m in data["lineCoverage"]["summary"]["methods"]}
    assert rows["Loops::Correct"]["metric"]["covered"] == rows["Loops::Correct"]["metric"]["lines"] > 0, rows
    unreachable = rows["Loops::Unreachable"]
    assert unreachable["metric"]["covered"] == unreachable["metric"]["lines"] - 1, unreachable
    assert unreachable["branches"]["covered"] == unreachable["branches"]["total"] - 1, unreachable
    expected = {"Correct": ("proved", ""), "Unreachable": ("proved", ""), "BadEntry": ("refuted", "loop invariant fails on entry"),
                "BadStep": ("refuted", "loop invariant is not preserved"),
                "Misplaced": ("skipped", "async loop invariants must come first"),
                "SharedField": ("skipped", "read only local values"), "Stale": ("refuted", "returns false")}
    assert {(c["method"], c["width"]) for c in data["checks"]} == {(m, w) for m in expected for w in (32, 64)}, data
    for check in data["checks"]:
        status, message = expected[check["method"]]
        assert check["status"] == status and message in check["message"], check

    dll = build(root / "assembly", "cs", """[assembly: System.Diagnostics.CodeAnalysis.ExcludeFromCodeCoverage]
static class All {
    [Prove] static bool Wrong() => false;
}""")
    data = report("--max-crap", "100", code=1)
    assert data["checks"][0]["status"] == "refuted" and not data["lineCoverage"]["available"], data
    assert data["lineCoverage"]["summary"]["violations"], data

print("ok   proof lines, branches, guarantees, CRAP, mutation scores, thresholds, exclusions, PDBs, baselines and diff")
