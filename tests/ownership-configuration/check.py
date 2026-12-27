"""Exercise shared-framework discovery with a .NET 8 library and a newer app."""
import json
from pathlib import Path
import subprocess
import sys

tool, assembly, reference, corelib = sys.argv[1:]


def check(name, status, reason, *options, code=1):
    result = subprocess.run(["dotnet", tool, assembly, "--only", name, "--report", "json",
                             "--widths", "32,64", *options], text=True, capture_output=True)
    assert result.returncode == code, (result.stdout, result.stderr)
    checks = json.loads(result.stdout)["checks"]
    assert sorted(c["width"] for c in checks) == [32, 64], checks
    for c in checks:
        assert c["method"] == name and c["status"] == status and reason in c["message"], c
    return checks


check("ReadRetries", "skipped", "Microsoft.Extensions.Configuration.Abstractions.dll, which was not found. Pass it with --ref", "--no-neighbours")
check("BorrowServices", "proved", "proved", code=0)
check("BorrowPoints", "proved", "proved", code=0)
check("TakeDocument", "proved", "proved", code=0)
# The app needs its own version of IConfiguration. The library's older
# reference assembly must not supply the app's parameter type.
older = Path(assembly).parent / "older" / Path(reference).name
check("ReadRetries", "skipped", "unsupported ownership parameter of type Microsoft.Extensions.Configuration.IConfiguration",
      "--ref", older)

# Only the .NET 8 library references Microsoft.Extensions.Configuration.dll.
# Finding ConfigurationRoot requires discovery to accept a newer version too.
refs = ["--ref", reference]
for options in [[], refs, ["--corelib", corelib]]:
    for c in check("ReadRetries", "conditional", "IConfiguration::get_Item(String)String", *options, code=0):
        assert [a["kind"] for a in c["assumptions"]] == ["borrowedReceiver"], c
        assert not c["problems"] and not c["diagnostics"], c
        root = "Microsoft.Extensions.Configuration!Microsoft.Extensions.Configuration.ConfigurationRoot::get_Item(String)String"
        assert root in c["uncheckedReceivers"] and root in c["message"], c
        assert "receiver implementations not checked" in c["message"], c
        assert not set(c["checkedReceivers"] or []).intersection(c["uncheckedReceivers"]), c
check("ReadRetries", "conditional", "requires an unconditional proof", "--require-unconditional")
check("WriteRetries", "skipped", "open virtual dispatch to Microsoft.Extensions.Configuration.IConfiguration::set_Item")
check("UntrustedRead", "skipped", "open virtual dispatch to Microsoft.Extensions.Configuration.IConfiguration::get_Item")
print("ok   IConfiguration accepts newer dependencies, rejects older ones and limits trust to the caller and overload")
