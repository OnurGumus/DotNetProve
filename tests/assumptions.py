"""Check that reports and exit codes expose assumptions a proof takes on trust."""
import json
import pathlib
import subprocess
import sys

work = pathlib.Path(sys.argv[1])
tool = work / "tool/DotNetProve.dll"


def run(project, *args, code=0):
    result = subprocess.run(["dotnet", tool, work / project / "Specs.dll", "--widths", "32,64", *args],
                            text=True, capture_output=True, timeout=300)
    assert result.returncode == code, (args, result.returncode, result.stdout, result.stderr)
    return result.stdout


def checks(project, *args, code=0):
    grouped = {}
    for check in json.loads(run(project, "--report", "json", *args, code=code))["checks"]:
        grouped.setdefault(check["method"], []).append(check)
    assert all(sorted(c["width"] for c in group) == [32, 64] for group in grouped.values()), grouped
    return grouped


# Each conditional proof and the methods whose Assume it takes on trust.
expected = {
    "assumptions": ({
        "HiddenInput": ["Scores::Trusted(Int32)Int32"], "HiddenByProve": ["Scores::TrustedByProve(Int32)Int32"],
        "Contradiction": ["Scores::Contradictory(Int32)Int32"], "Share": ["Scores::Trusted(Int32)Int32"],
        "Clean": ["Contracts::Clean(Int32)Int32"], "Weighted": ["Contracts::Clean(Int32)Int32"],
        "ThroughTwoContracts": ["Contracts::Clean(Int32)Int32"], "ReliesOnSpec": ["Contracts::Positive(Int32)Boolean"],
    }, {"StatedInput", "StatedInBody", "Established", "EstablishedInLoop", "EstablishedByForAll", "Implied", "ThroughRequires",
        "Owed", "PaidByCaller", "Positive"}, {"TooHigh", "OwedByCaller"}),
    "assumptions-fsharp": ({
        "hiddenInput": ["Scores::trusted(Int32)Int32"], "clean": ["Scores::clean(Int32)Int32"],
        "throughContract": ["Scores::clean(Int32)Int32"],
        "contradiction": ["Scores::contradictory(Int32)Int32"] * 2,
    }, {"statedInput", "statedByCase", "established"}, {"tooHigh"}),
}
for project, (conditional, proved, refuted) in expected.items():
    # The flag changes only which results are accepted, never the results.
    for flags, code in ((), 0), (("--require-unconditional",), 1):
        found = checks(project, *flags, code=code)
        assert found.keys() == conditional.keys() | proved | refuted, found.keys()
        for name, group in found.items():
            status = "conditional" if name in conditional else "proved" if name in proved else "refuted"
            for check in group:
                assert check["status"] == status, check
                assert [a["method"] for a in check["assumptions"]] == conditional.get(name, []), check
                assert all(a["kind"] == "assume" and a["source"]["line"] > 0 for a in check["assumptions"]), check
                assert check["expectationMet"] == (not flags or status != "conditional"), check
                assert ("requires an unconditional proof" in check["message"]) == (not check["expectationMet"]), check
                contradictory = [d for d in check["diagnostics"] if d["code"] == "PROVE011"]
                assert len(contradictory) == (name.lower() == "contradiction") and not any(d["isError"] for d in contradictory), check

message, = {a["message"] for c in checks("assumptions", "--only", "HiddenInput")["HiddenInput"] for a in c["assumptions"]}
assert "scores are validated on import" in message, message
output = run("assumptions", "--only", "HiddenInput", "--require-unconditional", "--report", "msbuild", code=1)
assert "error PROVE001: HiddenInput" in output and "requires an unconditional proof" in output, output
assert "proved" in run("assumptions", "--only", "Established", "--require-unconditional")
run("assumptions", "--require-unconditional", "--mutate", code=2)
print("ok   unverified assumptions, their propagation and --require-unconditional")
