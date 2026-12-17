"""Check conditional preservation independently of each workflow's main rule."""
import json
import subprocess
import sys

tool, dll, fixture = sys.argv[1:]


def check(name, expected, excluded):
    result = subprocess.run(["dotnet", tool, dll, "--only", name, "--infer",
                             "--widths", "32,64", "--report", "json"],
                            capture_output=True, text=True, timeout=60)
    assert result.returncode == 0, (result.stdout, result.stderr)
    report = json.loads(result.stdout)
    checks = [c for c in report["checks"] if c["method"] == name]
    assert report["expectationsMet"] and sorted(c["width"] for c in checks) == [32, 64], report
    for c in checks:
        assert c["status"] == "proved" and not c["problems"], c
        assert expected in c["message"] and excluded not in c["message"], c


if fixture == "histories-data-csharp":
    check("KeepsIdentity", "all commands preserve Active.OwnerId", "Retry preserves")
    # The transition swaps the two people but leaves both transaction IDs alone.
    check("StillDistinct", "all commands preserve Active.TransactionId", "all commands preserve Active.OwnerId")
    check("Balanced", "Retry preserves Partial.Total", "Charge preserves")
else:
    check("sameOrder", "Retry preserves Paid.orderId", "Pay preserves")
print("ok   " + fixture + " inferred field preservation at both widths")
