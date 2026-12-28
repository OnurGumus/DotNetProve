"""Pack development-only NuGet assets using the tool's exact version."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET

root = Path(__file__).resolve().parents[1]
assets = root / "packaging"
version = ET.parse(root / "src/DotNetProve/DotNetProve.csproj").findtext("PropertyGroup/Version")
output = Path(sys.argv[1]).resolve()
for package, files in {
    "DotNetProve.Annotations": ["build/DotNetProve.Annotations.props", "src/Prove.cs", "src/Prove.fs"],
    "DotNetProve.MSBuild": ["build/DotNetProve.MSBuild.targets", "tools/Proof.targets"],
}.items():
    with tempfile.TemporaryDirectory() as work:
        for name in ["README.md", "Integration.csproj"] + files:
            dest = Path(work) / name
            dest.parent.mkdir(exist_ok=True)
            if name.startswith("src/"):
                shutil.copyfile(root / "annotations" / dest.name, dest)
            else:
                dest.write_text((assets / dest.name).read_text().replace("@VERSION@", version))
        subprocess.run(["dotnet", "pack", "Integration.csproj", "-c", "Release", "-o", output,
                        "-p:PackageId=" + package, "-p:PackageVersion=" + version], cwd=work, check=True)
