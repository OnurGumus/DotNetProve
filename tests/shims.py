"""Bind two proof models to unchanged consumer IL. No third-party packages required."""
import json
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


def run(*args, code=0):
    p = subprocess.run(["dotnet", tool, specs, *args], capture_output=True, text=True, timeout=90)
    assert p.returncode == code, (args, p.stdout, p.stderr)
    return p.stderr if code == 2 else p.stdout


with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    api = "public class Price { public static int Quote(int x) => 0; }"
    real = build("Supplier", api)
    build("Tax", "public static class Fees { public static int Value() => 0; }")
    build("App", """public static class Cart {
        public static int Total(int x) => Price.Quote(x) + Fees.Value();
    }""", ["Supplier", "Tax"])
    specs = build("Checks", """static class Checks {
        [Prove] static bool Exact(int x) => Cart.Total(x) == x + 1;
        [Prove] static bool Wrong(int x) => Cart.Total(x) == x;
        [Prove] static bool Independent(int x) => x == 0 || x != 0;
    }""", ["App"])
    price = build("PriceModel", api.replace("=> 0", "=> x"))
    tax = build("TaxModel", "public static class Fees { public static int Value() => 1; }")
    wrong = build("WrongModel", api.replace("static ", ""))
    overload = build("Overload", api.replace("int x", "long x"))
    newer = build("NewSupplier", api, assembly="Supplier", version="2.0.0.0")
    baseline = json.loads(run("--report", "json", "--only", "Exact", code=1))
    assert baseline["checks"][0]["status"] == "refuted" and "shims" not in baseline
    # A model beside the specs must not be read twice.
    local = specs.parent / "model with spaces.dll"
    shutil.copy(price, local)
    first = ("--shim", f"Supplier={local}")
    both = (*first, "--shim", f"Tax={tax}")
    report = json.loads(run(*both, "--widths", "32,64", "--report", "json", code=1))
    assert [s["assembly"] for s in report["shims"]] == ["Supplier", "Tax"], report
    assert len(report["checks"]) == 6
    for c in report["checks"]:
        assert c["status"] == ("refuted" if c["method"] == "Wrong" else "conditional"), c
        assert "assuming Supplier" in c["message"] and "Tax 1.0.0.0" in c["message"]
    assert "proved (assuming" in run(*both, "--only", "Exact")
    assert "warning PROVE010" in run(*both, "--only", "Exact", "--report", "msbuild")
    assert "assuming Supplier" in run(*first, "--only", "Exact", code=1)
    explicit = ("--no-neighbours", "--ref", specs.parent / "App.dll", "--ref", specs.parent / "Tax.dll")
    assert "proved (assuming" in run(*explicit, "--ref", real, *both, "--only", "Exact")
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
        *(((*first, option), "cannot be combined") for option in ("--replay", "--infer", "--suggest")),
    ]:
        error = run(*args, code=2)
        assert reason in error, (args, error)
    local.unlink()
    again = json.loads(run("--report", "json", "--only", "Exact", code=1))
    assert again["checks"][0]["status"] == "refuted" and "shims" not in again
    print("ok   assembly shims")
