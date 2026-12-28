"""Install only the packages just built. Check opt-in, isolation and failure locations."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from xml.sax.saxutils import escape
from zipfile import ZipFile

feed = Path(sys.argv[1]).resolve()
root = Path(__file__).resolve().parents[1]
version = ET.parse(root / "src/DotNetProve/DotNetProve.csproj").findtext("PropertyGroup/Version")
sources = {
    "cs": """using System.Diagnostics.Contracts;
public class Example
{
    [Prove] public static bool Square(int x) => (long)x * x >= 0;
    public static int Constant()
    {
        Contract.Ensures(Contract.Result<int>() == 1);
        return 1;
    }
}
""",
    "fs": """module Example
open System.Diagnostics.Contracts
[<Prove>]
let square (x: int) = int64 x * int64 x >= 0L
let constant () =
    Contract.Ensures(Contract.Result<int>() = 1)
    1
""",
}

for package in ("DotNetProve.Annotations", "DotNetProve.MSBuild"):
    with ZipFile(feed / f"{package}.{version}.nupkg") as z:
        assert b"<developmentDependency>true" in z.read(package + ".nuspec")
        assert not any(name.endswith(".dll") for name in z.namelist())
        if package.endswith(".Annotations"):
            for ext in sources:
                assert z.read("src/Prove." + ext) == (root / "annotations" / ("Prove." + ext)).read_bytes()

with tempfile.TemporaryDirectory(prefix="prove package ") as tmp:
    work = Path(tmp)
    (work / "global.json").write_text('{"sdk":{"version":"10.0.100","rollForward":"latestFeature"}}')
    config = work / "NuGet.Config"
    config.write_text(f'<configuration><packageSources><clear/><add key="local" value="{escape(str(feed))}"/></packageSources></configuration>')
    env = dict(os.environ, NUGET_PACKAGES=str(work / "cache"), NuGetAudit="false")
    for ext, good in sources.items():
        project = work / ext
        project.mkdir()
        source = project / ("Example." + ext)
        source.write_text(good)
        order = '<Compile Include="Example.fs" />' if ext == "fs" else ""
        (project / ("Sample." + ext + "proj")).write_text(f"""<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net10.0</TargetFramework>
    <DotNetProveNuGetConfig>{escape(str(config))}</DotNetProveNuGetConfig>
  </PropertyGroup>
  <ItemGroup>
    {order}
    <PackageReference Include="DotNetProve.Annotations" Version="{version}" PrivateAssets="all" />
    <PackageReference Include="DotNetProve.MSBuild" Version="{version}" PrivateAssets="all" />
  </ItemGroup>
</Project>""")

        def build(*args, failure=False):
            run = subprocess.run(["dotnet", "build", "-c", "Release", *args], cwd=project, env=env,
                                 text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if bool(run.returncode) != failure:
                sys.exit(run.stdout)
            return run.stdout

        build()
        out = project / "bin/Release/net10.0"
        assert not list(project.rglob("dotnet-prove"))
        assert "DotNetProve" not in (out / "Sample.deps.json").read_text()
        assembly = out / "Sample.dll"
        ordinary = assembly.read_bytes()
        build("-p:Prove=true")
        assert assembly.read_bytes() == ordinary
        assert any(p.read_bytes() != ordinary for p in project.glob("obj/**/artifacts/bin/**/Sample.dll"))
        source.write_text(good.replace("= 1", "= 2"))
        build()
        failure = build("-p:Prove=true", failure=True)
        if not re.search(r'Example\.' + ext + r'\(\d+,\d+\): error PROVE', failure):
            sys.exit(failure)
        print(f"ok   {ext} annotation package, isolated build and proof diagnostic")
