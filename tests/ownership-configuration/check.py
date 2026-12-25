"""Exercise a real shared-framework interface from a .NET 11 console build."""
import json
import subprocess
import sys

tool, assembly, reference = sys.argv[1:]


def check(name, status, reason, *options, code=1):
    result = subprocess.run(["dotnet", tool, assembly, "--only", name, "--report", "json",
                             "--widths", "32,64", *options], text=True, capture_output=True)
    assert result.returncode == code, (result.stdout, result.stderr)
    checks = json.loads(result.stdout)["checks"]
    assert sorted(c["width"] for c in checks) == [32, 64], checks
    for c in checks:
        assert c["method"] == name and c["status"] == status and reason in c["message"], c
    return checks


check("ReadRetries", "skipped", "Microsoft.Extensions.Configuration.Abstractions.dll, which was not found. Pass it with --ref")
refs = ["--ref", reference]
for c in check("ReadRetries", "conditional", "IConfiguration::get_Item(String)String", *refs, code=0):
    assert [a["kind"] for a in c["assumptions"]] == ["borrowedReceiver"], c
check("ReadRetries", "conditional", "requires an unconditional proof", *refs, "--require-unconditional")
check("WriteRetries", "skipped", "open virtual dispatch to Microsoft.Extensions.Configuration.IConfiguration::set_Item", *refs)
check("UntrustedRead", "skipped", "open virtual dispatch to Microsoft.Extensions.Configuration.IConfiguration::get_Item", *refs)
print("ok   IConfiguration getter trust is conditional and limited to the caller and overload")
