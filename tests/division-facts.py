"""Check the emitted division lemmas as goals, without assuming any of them."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

tool, assembly = sys.argv[1:]


def query(method):
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, TMPDIR=tmp, PROVE_KEEP="1")
        env.pop("DOTNETPROVE_CACHE_FILE", None)
        subprocess.run(["dotnet", tool, assembly, "--only", method, "--widths", "64"],
                       env=env, check=True)
        script, = Path(tmp).glob("*.smt2")
        return script.read_text()


# Two remainders alone used to introduce expensive division circuits.
plain = query("RemaindersOnly")
if "(bvsrem " not in plain or "(bvsdiv " in plain:
    sys.exit("Unexpected division in remainder-only query")

for method in ("SignedDivision32", "SignedDivision64", "UnsignedDivision32", "UnsignedDivision64",
               "MixedDivision", "CrossedRemainders"):
    # These scalar specs have no input restrictions. All assertions before
    # the first push are lemmas. Prove them jointly from definitions alone,
    # then recheck the original obligations with every lemma removed.
    prefix, goals = query(method).split("(push)", 1)
    lines = prefix.splitlines()
    facts = [line[len("(assert "):-1] for line in lines if line.startswith("(assert ")]
    # CrossedRemainders has no division. Its order facts must still hold
    # when the two values in each subtraction come from different inputs.
    operation = "bvsub " if method == "CrossedRemainders" else "rem "
    if not any(operation in fact for fact in facts):
        sys.exit(f"{method}: missing arithmetic facts")
    definitions = [line for line in lines if line.startswith(("(declare-const ", "(define-fun "))]
    check = ["(push)", f"(assert (not (and {' '.join(facts)})))", "(check-sat)", "(pop)"]
    original = [line for line in goals.splitlines() if not line.startswith(("(echo ", "(get-value "))]
    script = "\n".join(definitions + check + ["(push)"] + original)
    result = subprocess.run([os.environ.get("Z3", "z3"), "-in", "-smt2"], text=True,
                            input=script, capture_output=True, timeout=30)
    expected = ["unsat", "unsat", "unsat"]
    if method == "MixedDivision":
        expected = ["unsat", "sat"]
    elif method == "CrossedRemainders":
        expected = ["unsat", "sat", "unsat"]
    if result.returncode or result.stdout.split() != expected:
        sys.exit(f"{method}: expected {expected}, got {result.stdout} {result.stderr}")

print("ok   division facts and unassisted comparisons at 32 and 64 bits")
