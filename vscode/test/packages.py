"""Check all six packages before any upload, including in the publishing job."""
import hashlib
import json
import sys
import xml.etree.ElementTree as etree
from pathlib import Path
from zipfile import ZipFile


def require(condition, message):
    if not condition:
        raise SystemExit(message)


version = sys.argv[1]
missing = {f"{os}-{arch}" for os in ("darwin", "linux", "win32") for arch in ("arm64", "x64")}
common = None
for filename in sys.argv[2:]:
    with ZipFile(filename) as package:
        require(package.testzip() is None, f"Broken zip {filename}")
        identity = etree.fromstring(package.read("extension.vsixmanifest")).find(".//{*}Identity")
        target = identity.get("TargetPlatform")
        require(target in missing and Path(filename).name == f"dotnetprove-{version}-{target}.vsix", filename)
        missing.remove(target)
        config = json.loads(package.read("extension/package.json"))
        for key, field, expected in (("Id", "name", "dotnetprove"), ("Publisher", "publisher", "novian"),
                                     ("Version", "version", version)):
            require(identity.get(key) == config[field] == expected, f"Unexpected {key} in {filename}")
        files = {name: hashlib.sha256(package.read(name)).digest() for name in package.namelist()
                 if name.startswith("extension/") and not name.startswith("extension/tool/z3/")}
        require(config["contributes"]["mcpServerDefinitionProviders"][0]["id"] == "dotnetProve.mcp", filename)
        skill = config["contributes"]["chatSkills"][0]["path"]
        require(skill == "./tool/skills/dotnet-prove/SKILL.md", filename)
        for name in ("tool/ModelContextProtocol.Core.dll", skill[2:], "tool/skills/dotnet-prove/references/csharp.md",
                     "tool/skills/dotnet-prove/references/fsharp.md", "tool/DotNetProve.runtimeconfig.json",
                     "tool/DotNetProve.deps.json", "tool/DotNetProve.dll", "tool/ProofBuild.dll", "DotNetProve.props", "DotNetProve.targets",
                     "extension.js", "discovery.js", "contractActions.js", "proofApi.js", "check.js", "quickFix.js", "codeLens.js",
                     "counterexamples.js", "unquote.js", "contracts.js", "coverage.js",
                     "coverage/proved.svg", "coverage/partial.svg", "coverage/failed.svg", "coverage/unknown.svg"):
            require("extension/" + name in files, f"Missing {name} in {filename}")
        require(common is None or files == common, f"Inconsistent extension payload in {filename}")
        common = files
        windows = target.startswith("win32")
        arm = target.endswith("arm64")
        binary = "extension/tool/z3/z3"
        require((binary if windows else binary + ".exe") not in package.namelist(), f"Extra solver in {filename}")
        solver = package.getinfo(binary + (".exe" if windows else ""))
        data = package.read(solver)
        if windows:
            offset = int.from_bytes(data[60:64], "little")
            correct = data[offset:offset+4] == b"PE\0\0" and int.from_bytes(data[offset+4:offset+6], "little") == (0xaa64 if arm else 0x8664)
        elif target.startswith("linux"):
            correct = data[:4] == b"\x7fELF" and int.from_bytes(data[18:20], "little") == (183 if arm else 62)
        else:
            correct = data[:4] == b"\xcf\xfa\xed\xfe" and int.from_bytes(data[4:8], "little") == (0x100000c if arm else 0x1000007)
        require(correct and (windows or (solver.external_attr >> 16) & 0o111), f"Wrong solver in {filename}")
        print("Verified", filename)
require(not missing, f"Missing targets {missing}")
