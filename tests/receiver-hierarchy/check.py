"""An omitted assembly can hide the interface mapping of a loaded override."""
import json
from pathlib import Path
import subprocess
import sys

tool, directory = map(Path, sys.argv[1:])


def check(status, message, *references):
    args = ["dotnet", tool, directory / "Specs.dll", "--no-neighbours",
            "--only", "ReadConfig", "--widths", "32,64", "--report", "json"]
    for name in references:
        args.extend(["--ref", directory / name])
    result = subprocess.run(args, text=True, capture_output=True)
    assert result.returncode == (0 if status == "proved" else 1), (result.stdout, result.stderr)
    checks = json.loads(result.stdout)["checks"]
    assert sorted(c["width"] for c in checks) == [32, 64], checks
    for c in checks:
        assert c["method"] == "ReadConfig" and c["status"] == status and message in c["message"], c


check("proved", "Parent!Settings::Get", "Parent.dll")
check("skipped", "unresolved receiver hierarchy for CachingSettings. Supply missing dependencies with --ref", "Child.dll")
check("error", "write through a shared borrow at CachingSettings::Get", "Parent.dll", "Child.dll")
print("ok   receiver dispatch checks loaded overrides and skips missing bases")
