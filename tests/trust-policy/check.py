"""Exercise approval separately from the proof verdict and strict mode."""
import json
import os
from pathlib import Path
import subprocess
import sys

tool, cs, fs = map(Path, sys.argv[1:])


def run(dll, *options, code=0, editor=False):
    result = subprocess.run(["dotnet", tool, dll, "--widths", "32,64", "--report",
                             "msbuild" if editor else "json", *options],
                            env=dict(os.environ, DOTNETPROVE_EDITOR="1" if editor else "0"),
                            capture_output=True, text=True)
    assert result.returncode == code, (options, result.returncode, result.stderr, result.stdout[:1000])
    if code == 2:
        return result.stderr + result.stdout
    rows = ([json.loads(line.removeprefix("PROVE_EDITOR ")) for line in result.stdout.splitlines()
             if line.startswith("PROVE_EDITOR ")] if editor else json.loads(result.stdout)["checks"])
    grouped = {}
    for row in rows:
        grouped.setdefault(row["name" if editor else "method"], []).append(row)
    assert grouped and all(sorted(c["width"] for c in group) == [32, 64] for group in grouped.values()), grouped
    return grouped


def accepted(group):
    for check in group:
        assert check["status"] == "conditional" and check["expectationMet"], check
        assert "accepted by policy" in check["message"] and "conditional on" not in check["message"], check
        assert check["assumptions"] and all(a["accepted"] for a in check["assumptions"]), check


policy = cs.parent / "dotnet-prove.json"
policy.write_text(json.dumps({"trust": [
    {"type": "Microsoft.Extensions.Configuration.IConfiguration", "members": "getters",
     "contracts": ["BorrowedReceiver"]},
    {"type": "External", "members": "*", "contracts": ["NoAlloc", "NoThrow"]},
    {"type": "External", "members": "Floor(Int32)Int32", "contracts": ["AssumeContract"]}
]}))
rows = run(cs, "--require-trusted", code=1)
for method in ("Exact", "Getter", "Any", "ReadDirectly", "ReadHost", "Local", "Indirect", "Value",
               "Stable", "Named", "Native", "Effects", "Allocation", "Quote", "ApprovedCaller"):
    accepted(rows[method])
for method in ("WrongOverload", "Fake", "Setter", "Write", "Unrelated"):
    for c in rows[method]:
        assert c["status"] == "skipped" and not c["expectationMet"] and "open virtual dispatch" in c["message"], c
for name in ("Mixed", "MixedHelpers", "Hidden"):
    for c in rows[name]:
        assert sorted(a["accepted"] for a in c["assumptions"]) == [False, True], c
        assert c["status"] == "conditional" and not c["expectationMet"], c
for c in rows["Mutation"]:
    assert not c["expectationMet"] and "write through a shared borrow" in c["message"], c
for c in rows["BadInput"]:
    assert c["status"] == "refuted" and "breaks the Requires" in c["message"], c
for c in rows["Effects"]:
    assert sorted(a["kind"] for a in c["assumptions"]) == ["trustedContract", "trustedEffect", "trustedEffect"], c

editor = run(cs, code=1, editor=True)
for name in ("ReadDirectly", "ReadHost", "Value", "Local", "Indirect", "Stable", "ApprovedCaller"):
    assert all(c["proved"] and "accepted by policy" in c["result"] for c in editor[name]), editor[name]
for name in ("Mixed", "MixedHelpers", "Hidden", "Mutation", "BadInput", "Write"):
    assert all(not c["proved"] for c in editor[name]), editor[name]
for c in run(cs, "--only", "ReadDirectly", "--require-unconditional", code=1)["ReadDirectly"]:
    assert c["status"] == "conditional" and not c["expectationMet"], c
fsharp = run(fs, "--require-trusted")
for name in ("size", "read", "local"):
    accepted(fsharp[name])
for name in ("Value", "ApprovedCaller", "ReadHost"):
    accepted(run(cs, "--only", name, "--require-trusted")[name])
for c in run(cs, "--trust-file", "none", "--only", "Effects", code=1)["Effects"]:
    assert not c["expectationMet"] and "NoAlloc" in c["message"], c
override = cs.parent / "override.json"
override.write_text('{"trust":[]}')
for c in run(cs, "--trust-file", override, "--only", "ReadDirectly", code=1)["ReadDirectly"]:
    assert c["status"] == "skipped", c
override.write_text('{"trust":[{"type":"External","members":"*","contracts":["Misspelt"]}]}')
assert "unknown trust contract" in run(cs, "--trust-file", override, code=2)
run(cs, "--require-trusted", "--require-unconditional", code=2)
print("ok   trust policy, C# and F# annotations, mixed dependencies, strict mode and editor results")
