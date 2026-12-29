import json
import subprocess
import sys

tool, assembly = sys.argv[1:]
base = ["dotnet", tool, assembly, "--widths", "32,64"]
for args in ([], ["--use-bodies"]):
    run = subprocess.run(base + args + ["--report", "json"], text=True, capture_output=True)
    assert run.returncode == 1, run
    results = {(c["method"], c["width"]): c for c in json.loads(run.stdout)["checks"]}
    for width in (32, 64):
        invariant = results["PassBroken", width]
        assert invariant["status"] == "refuted" and "before passing it" in invariant["message"], invariant
        assert not invariant["usedBodies"] and not invariant["weakContracts"], invariant
        for name, callee in [("WeakKeeps", "Weak"), ("ValidCall", "Bounded")]:
            row = results[name, width]
            assert row["status"] == ("proved" if args else "refuted"), row
            assert row["usedBodies" if args else "weakContracts"] == [f"Contracts::{callee}(Int32)Int32"], row
            assert not row["problems"] and row["expectationMet"] == bool(args), row
        for name in ("BadCall", "Wrong", "Dispatch", "UnknownBody", "MutualBase", "HelperBase"):
            row = results[name, width]
            assert row["status"] == "refuted" and not row["usedBodies"] and not row["weakContracts"], row
            assert ("breaks the Requires" if name == "BadCall" else "returns false") in row["message"], row
    one = subprocess.run(base + args + ["--only", "WeakKeeps"], text=True, capture_output=True)
    assert one.returncode == (0 if args else 1), one
    assert one.stdout.count("implementation of Contracts::Weak" if args else "contract of Contracts::Weak is too weak") == 2, one
print("ok   weak contracts and opt-in body verification")
