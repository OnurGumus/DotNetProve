"""Exercise approval separately from the proof verdict and strict mode."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

tool, cs, fs = (Path(arg).resolve() for arg in sys.argv[1:])


def run(dll, *options, code=0, editor=False, cwd=None):
    result = subprocess.run(["dotnet", tool, dll, "--widths", "32,64", "--report",
                             "msbuild" if editor else "json", *options],
                            env=dict(os.environ, DOTNETPROVE_EDITOR="1" if editor else "0"),
                            capture_output=True, text=True, cwd=cwd)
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


# The launch directory must never authorize a different project's assembly.
with TemporaryDirectory() as tmp:
    root = Path(tmp)
    foreign = root / "other"
    foreign.mkdir()
    (foreign / "dotnet-prove.json").write_text(json.dumps({"trust": [
        {"type": "ILocal", "members": "*", "contracts": ["BorrowedReceiver"]}
    ]}))
    project = root / "project"
    project.mkdir()
    (project / ".git").touch()
    dll = project / cs.name
    dll.write_bytes(cs.read_bytes())
    (project / "Library.dll").write_bytes((cs.parent / "Library.dll").read_bytes())
    for c in run(dll, "--only", "Mixed", "--require-trusted", cwd=foreign, code=1)["Mixed"]:
        assert c["status"] == "conditional" and not c["expectationMet"], c
    accepted(run(dll, "--only", "Mixed", "--require-trusted", "--trust-file",
                 foreign / "dotnet-prove.json", cwd=foreign)["Mixed"])

    # Change only the call's assembly reference. The serialized trust
    # attribute still names Library, which supplies an identical signature.
    mismatch = project / "Mismatch.dll"
    image = cs.read_bytes()
    assert image.count(b"\0Library\0") == 1
    mismatch.write_bytes(image.replace(b"\0Library\0", b"\0Missing\0"))
    for c in run(mismatch, "--only", "BoundaryEffects", "--trust-file", "none",
                 "--no-neighbours", "--ref", project / "Library.dll", code=1)["BoundaryEffects"]:
        assert c["status"] == "skipped" and "assembly mismatch for trust target" in c["message"], c

policy = cs.parent / "dotnet-prove.json"
policy.write_text(json.dumps({"trust": [
    {"type": "Microsoft.Extensions.Configuration.IConfiguration", "members": "getters",
     "contracts": ["BorrowedReceiver"]},
    {"type": "External", "members": "*", "contracts": ["NoAlloc", "NoThrow"]},
    {"type": "Library", "members": "Score(Int32)Int32", "contracts": ["AssumeContract"]},
    {"type": "Cases", "members": "Other(Int32)Int32", "contracts": ["NoAlloc"]},
    {"type": "External", "members": "Echo<Int32>(Int32)Int32", "contracts": ["AssumeContract"]},
    {"type": "External", "members": "Floor(Int32)Int32", "contracts": ["AssumeContract"]}
]}))
rows = run(cs, "--require-trusted", code=1)
assert "get_Unused" not in rows and "get_Size" not in rows, rows.keys()
for c in rows["ClosedString"]:
    assert c["status"] == "conditional" and not c["expectationMet"], c
    assert [a["accepted"] for a in c["assumptions"]] == [False], c
for method in ("CheckThrow", "CheckBoth", "ClosedInt", "Exact", "Getter", "Any", "ReadDirectly",
               "ReadHost", "Local", "Indirect", "Value", "Stable", "Named", "Native", "Effects",
               "Allocation", "Quote", "ApprovedCaller", "Referenced", "NamedAllocation",
               "BoundaryWrite", "BoundaryReadOnly", "BoundaryContract", "BoundaryBorrow", "BoundaryEffects", "BoundaryMixed"):
    accepted(rows[method])
for c in rows["BoundaryEffects"]:
    assert [a["kind"] for a in c["assumptions"]] == ["trustedBoundary", "trustedBoundary"], c
for name, reason in (("BoundaryBadInput", "breaks the Requires"), ("BoundaryArgument", "divides by zero"),
                     ("BoundaryUnknown", "returns false"), ("BoundaryIndependent", "returns false"),
                     ("BoundaryMutable", "returns false"), ("BoundaryReachable", "returns false"),
                     ("BoundaryAfter", "returns false")):
    for c in rows[name]:
        assert c["status"] == "refuted" and not c["expectationMet"] and reason in c["message"], c
for c in rows["BoundaryTransfer"]:
    assert not c["expectationMet"] and "transfer requires an owned reference" in c["message"], c
for c in rows["NamedAllocation"]:
    assert sorted(a["kind"] for a in c["assumptions"]) == ["opaqueDeterministic", "trustedEffect", "trustedEffect"], c
for c in run(cs, "--only", "Referenced", "--trust-file", "none", "--require-trusted", code=1)["Referenced"]:
    assert c["status"] == "conditional" and not c["expectationMet"], c
    assert [a["accepted"] for a in c["assumptions"]] == [False], c
for c in run(cs, "--only", "NamedAllocation", "--trust-file", "none", code=1)["NamedAllocation"]:
    assert c["status"] == "skipped" and "cannot check allocation" in c["message"], c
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
for name in ("ReadDirectly", "ReadHost", "Value", "Local", "Indirect", "Stable", "ApprovedCaller", "BoundaryEffects"):
    assert all(c["proved"] and c["coverageConditional"] and "accepted by policy" in c["result"] for c in editor[name]), editor[name]
for name in ("Mixed", "MixedHelpers", "Hidden", "Mutation", "BadInput", "Write", "BoundaryUnknown"):
    assert all(not c["proved"] for c in editor[name]), editor[name]
for name in ("ReadDirectly", "ClosedInt", "CheckThrow", "BoundaryEffects"):
    for c in run(cs, "--only", name, "--require-unconditional", code=1)[name]:
        assert c["status"] == "conditional" and not c["expectationMet"], c
fsharp = run(fs, "--require-trusted")
for name in ("size", "read", "local", "boundary"):
    accepted(fsharp[name])
for name in ("Value", "ApprovedCaller", "ReadHost"):
    accepted(run(cs, "--only", name, "--require-trusted")[name])
for c in run(cs, "--trust-file", "none", "--only", "Effects", code=1)["Effects"]:
    assert not c["expectationMet"] and "NoAlloc" in c["message"], c
for c in run(cs, "--trust-file", "none", "--only", "BoundaryMixed", "--require-trusted", code=1)["BoundaryMixed"]:
    assert sorted(a["accepted"] for a in c["assumptions"]) == [False, True] and not c["expectationMet"], c
override = cs.parent / "override.json"
override.write_text(json.dumps({"trust": [
    {"type": "Library", "members": "*", "contracts": ["*"]},
    {"type": "Platform", "members": "*", "contracts": ["*"]},
    {"type": "Microsoft.Extensions.Configuration.IConfiguration", "members": "getters", "contracts": ["*"]},
    {"type": "Cache", "members": "*", "contracts": ["*"]}
]}))
for c in run(cs, "--trust-file", override, "--only", "PlatformSame", code=1)["PlatformSame"]:
    assert c["status"] == "refuted" and not c["opaqueAssumptions"], c
for name in ("Referenced", "ReadHost", "Mutation", "PlatformRead"):
    approved = run(cs, "--trust-file", override, "--only", name, "--require-trusted")[name]
    accepted(approved)
    if name == "Mutation":
        assert all(c["uncheckedReceivers"] for c in approved), approved
for c in run(cs, "--trust-file", override, "--only", "Write", code=1)["Write"]:
    assert c["status"] == "skipped", c
override.write_text('{"trust":[{"type":"External","members":"*","contracts":["AssumeContract"]}]}')
for name in ("ClosedInt", "ClosedString"):
    accepted(run(cs, "--trust-file", override, "--only", name, "--require-trusted")[name])
override.write_text('{"trust":[]}')
for c in run(cs, "--trust-file", override, "--only", "ReadDirectly", code=1)["ReadDirectly"]:
    assert c["status"] == "skipped", c
override.write_text('{"trust":[{"type":"External","members":"*","contracts":["Misspelt"]}]}')
assert "unknown trust contract" in run(cs, "--trust-file", override, code=2)
run(cs, "--require-trusted", "--require-unconditional", code=2)
print("ok   trust policy, C# and F# annotations, mixed dependencies, strict mode and editor results")
