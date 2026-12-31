"""Bind two proof models to unchanged consumer IL. No third-party packages required."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

tool = Path(sys.argv[1]).resolve()
root = Path(__file__).resolve().parents[1]


def build(name, source, refs=(), assembly=None, version="1.0.0.0"):
    folder = work / name
    folder.mkdir()
    (folder / "Code.cs").write_text(source)
    if name == "Checks":
        shutil.copy(root / "annotations/Prove.cs", folder)
    projects = "".join(f'<ProjectReference Include="../{ref}/{ref}.csproj" />' for ref in refs)
    (folder / f"{name}.csproj").write_text(f'''<Project Sdk="Microsoft.NET.Sdk">
      <PropertyGroup>
        <TargetFramework>net10.0</TargetFramework>
        <AssemblyName>{assembly or name}</AssemblyName>
        <AssemblyVersion>{version}</AssemblyVersion>
      </PropertyGroup>
      <ItemGroup>{projects}</ItemGroup>
    </Project>''')
    subprocess.run(["dotnet", "build", folder, "-c", "Release", "-v:q", "-m:1", "-p:NuGetAudit=false"], check=True)
    return folder / "bin/Release/net10.0" / f"{assembly or name}.dll"


def run(*args, code=0, editor=False):
    env = dict(os.environ, DOTNETPROVE_EDITOR="1") if editor else None
    p = subprocess.run(["dotnet", tool, specs, *args], env=env, capture_output=True, text=True, timeout=90)
    assert p.returncode == code, (args, p.stdout, p.stderr)
    return p.stderr if code == 2 else p.stdout


with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    # Different arrays of the same size emit identically named private
    # storage types in the consumer and both models.
    data = "internal static class DataA { internal static int[] Read() => new[] { 1, 2, 3, 4, 5, 6 }; }"
    api = """public class Price {
        public static int Quote(int x) => 0;
        public static int Echo(int x) => x;
    }"""
    real = build("Supplier", api)
    build("Tax", "public static class Fees { public static int Value() => 0; }")
    build("App", """public static class Cart {
        public static int Total(int x) => Price.Quote(x) + Fees.Value();
    }""", ["Supplier", "Tax"])
    specs = build("Checks", data + """
    public struct Arena {
        public ObjectScope OpenObjectScope() => default;
        public ref struct ObjectScope : System.IDisposable { public void Dispose() { } }
    }
    static class Checks {
        [NoEscape] static int Scoped(Arena arena) {
            using (arena.OpenObjectScope()) return Price.Echo(1);
        }
        [Prove] static bool Exact(int x) => Cart.Total(x) == x + 1;
        [Prove] static bool Wrong(int x) => Cart.Total(x) == x;
        enum State { Initial, Quoted }
        enum Command { Quote }
        static State Step(State before, Command command) => Price.Quote(1) == 1 ? State.Quoted : before;
        [Reachable(nameof(Step), nameof(State.Initial))]
        static bool HasQuote(State state) => state == State.Quoted;
        [Prove] static bool Independent(int x) => x == 0 || x != 0;
    }""", ["App", "Supplier"])
    price = build("PriceModel", api.replace("=> 0", "=> x") + data.replace("DataA", "DataB").replace("1, 2", "7, 8"))
    tax = build("TaxModel", "public static class Fees { public static int Value() => 1; }" +
                data.replace("DataA", "DataC").replace("1, 2", "9, 0"))
    for dll in (specs, price, tax):
        assert b"<PrivateImplementationDetails>" in dll.read_bytes(), dll
    collision = build("Collision", api + "public class DataA { }")
    wrong = build("WrongModel", api.replace("static ", ""))
    overload = build("Overload", api.replace("Quote(int x)", "Quote(long x)"))
    newer = build("NewSupplier", api, assembly="Supplier", version="2.0.0.0")
    baseline = json.loads(run("--report", "json", "--only", "Exact", code=1))
    assert baseline["checks"][0]["status"] == "refuted" and "shims" not in baseline
    goal, = json.loads(run("--only", "HasQuote", "--report", "json", code=1))["checks"]
    assert goal["status"] == "unreachable" and not goal["witness"], goal
    # A model beside the specs must not be read twice.
    local = specs.parent / "model with spaces.dll"
    shutil.copy(price, local)
    first = ("--shim", f"Supplier={local}")
    both = (*first, "--shim", f"Tax={tax}")
    report = json.loads(run(*both, "--widths", "32,64", "--report", "json", code=1))
    assert [s["assembly"] for s in report["shims"]] == ["Supplier", "Tax"], report
    assert len(report["checks"]) == 10
    for c in report["checks"]:
        assert c["status"] == ("refuted" if c["method"] == "Wrong" else "conditional"), c
        if c["method"] == "HasQuote":
            assert "history = [Quote]" in c["witness"], c
        assert "assuming Supplier" in c["message"] and "Tax 1.0.0.0" in c["message"]
    assert "proved (assuming" in run(*both, "--only", "Exact")
    output = run(*both, "--only", "Exact", "--report", "msbuild", editor=True)
    assert "warning PROVE010" in output
    badge, = [json.loads(line.removeprefix("PROVE_EDITOR ")) for line in output.splitlines()
              if line.startswith("PROVE_EDITOR ")]
    assert badge["name"] == "Exact" and badge["ok"] and not badge["proved"] and badge["coverageConditional"], badge
    assert "assuming Supplier" in run(*first, "--only", "Exact", code=1)
    explicit = ("--no-neighbours", "--ref", specs.parent / "App.dll", "--ref", specs.parent / "Tax.dll")
    assert "proved (assuming" in run(*explicit, "--ref", real, *both, "--only", "Exact")
    local.unlink()
    first = ("--shim", f"Supplier={price}")
    for args, reason in [
        (("--shim", "invalid"), "AssemblyName="),
        (("--shim", "Supplier=missing.dll"), "implementation assembly"),
        (("--shim", f"Checks={price}"), "cannot replace"),
        (("--shim", f"Missing={price}"), "exactly one"),
        ((*first, "--shim", f"Supplier={tax}"), "duplicate"),
        ((*first, "--ref", real), "exactly one"),
        ((*first, *explicit, "--ref", newer), "does not match"),
        (("--shim", f"Supplier={wrong}"), "matching signatures"),
        (("--shim", f"Supplier={overload}"), "matching signatures"),
        (("--shim", f"Supplier={tax}"), "matching definition"),
        (("--shim", f"Supplier={collision}"), "ambiguous type DataA"),
        *(((*first, option), "cannot be combined") for option in ("--replay", "--infer", "--suggest")),
    ]:
        error = run(*args, code=2)
        assert reason in error, (args, error)
    again = json.loads(run("--report", "json", "--only", "Exact", code=1))
    assert again["checks"][0]["status"] == "refuted" and "shims" not in again
    print("ok   assembly shims")
