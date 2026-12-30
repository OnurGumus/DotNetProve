#!/usr/bin/env python3
"""Results of a run that ends early: by --budget, or because it is told to stop."""
import json
import os
import shutil
import signal
import subprocess
import sys
import time
from pathlib import Path

tool = Path(sys.argv[1]).resolve() / "tool/DotNetProve.dll"
work = Path(sys.argv[1]).resolve() / "run-control"
work.mkdir()
here = Path(__file__).parent
subprocess.run(["dotnet", "build", here, "-c", "Release", "-o", work / "specs", "-v:q", "-nologo"], check=True)
solver = os.environ.get("Z3") or shutil.which("z3")
if os.name == "nt" or not solver:
    print("ok   run control (skipped: needs a POSIX shell and Z3)")
    sys.exit()

pids = work / "solvers"
slow = work / "slow-solver"
# 271828183 as Z3 receives it. exec keeps the process id.
slow.write_text(f"""#!/bin/sh
if grep -Eqi '1033c4d7|271828183' "$1"; then echo $$ >> "{pids}"; exec sleep 300; fi
if [ -n "$DELAY_LAST" ] && grep -Eqi '12b9b0a1|314159265' "$1"; then sleep 1; fi
exec "{Path(solver).resolve()}" "$@"
""")
slow.chmod(0o755)


# A wrapper that stays in front of its solver.
nested = work / "nested-solver"
nested.write_text(f"""#!/bin/sh
"{slow}" "$1" &
wait
""")
nested.chmod(0o755)


def default_signals():
    # A shell starts background jobs with SIGINT ignored.
    signal.signal(signal.SIGINT, signal.SIG_DFL)
    signal.signal(signal.SIGTERM, signal.SIG_DFL)


def start(*args, signals=default_signals, solver=slow, env=None):
    pids.write_text("")
    return subprocess.Popen(["dotnet", tool, work / "specs/Specs.dll", "--widths", "64", "--jobs", "2", "--z3", solver, *args],
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, preexec_fn=signals,
                            env=dict(os.environ, **(env or {})))


def solvers_stopped():
    started = [int(p) for p in pids.read_text().split()]
    assert started, "the slow question was never asked"
    for _ in range(50):
        alive = [p for p in started if subprocess.run(["kill", "-0", str(p)], capture_output=True).returncode == 0]
        if not alive:
            return
        time.sleep(0.1)
    raise AssertionError(f"solvers {alive} outlived the prover")


def statuses(report):
    return {c["method"]: c["status"] for c in report["checks"]}


# The budget covers the whole run. The other checks keep their verdicts.
begin = time.monotonic()
run = start("--budget", "8000")
text, _ = run.communicate(timeout=60)
assert run.returncode == 1 and time.monotonic() - begin < 20, text
rows = [line for line in text.splitlines() if line.startswith(("ok  ", "FAIL"))]
assert [r.split()[:2] for r in rows] == [["ok", "first"], ["FAIL", "stuck"], ["ok", "last"], ["ok", "wrong"]], text
assert "skipped: the 8000 ms --budget ended before this check finished" in rows[1], text
assert "Specs::square (2 times)" in rows[1] and "Ensures" in rows[1], text
solvers_stopped()
run = start("--budget", "8000", "--report", "json")
text, _ = run.communicate(timeout=60)
report = json.loads(text)
assert not report["expectationsMet"] and statuses(report) == {"first": "proved", "stuck": "skipped", "last": "proved", "wrong": "refuted"}, report
profiles = {c["method"]: c["profile"] for c in report["checks"]}
assert {name for name, profile in profiles.items() if profile["budgetExpired"]} == {"stuck"}, profiles
assert profiles["stuck"]["solverCalls"] > 0 and profiles["stuck"]["solverMs"] > 0, profiles
assert profiles["stuck"]["inlinedHelpers"] == [{"method": "Specs::square(Int32)Int32", "count": 2}], profiles
assert profiles["first"]["inlinedHelpers"] == [], profiles
for c in report["checks"]:
    p = c["profile"]
    assert 0 <= p["symbolicMs"] + p["loopInferenceMs"] + p["solverMs"] < c["elapsedMs"] + 2, c
solvers_stopped()
for bad in (["--budget", "0"], ["--budget", "x"], ["--budget", "5", "--suggest"]):
    p = start(*bad)
    text, _ = p.communicate(timeout=60)
    assert p.returncode == 2 and "--budget" in text, text

# Text appears while the run goes on, in the usual order. Stopping it prints
# the finished checks that waited, and leaves no solver behind.
run = start()
line = run.stdout.readline()
assert line.startswith("ok   first ") and run.poll() is None, line
while not pids.read_text():
    time.sleep(0.1)
time.sleep(3)
run.send_signal(signal.SIGTERM)
rest, _ = run.communicate(timeout=20)
assert rest.startswith("ok   last ") and "stuck" not in rest, rest
solvers_stopped()
run = start("--report", "json")
while not pids.read_text():
    time.sleep(0.1)
time.sleep(3)
run.send_signal(signal.SIGINT)
report = json.loads(run.communicate(timeout=20)[0])
assert report["partial"] and not report["expectationsMet"] and report["error"], report
assert statuses(report) == {"first": "proved", "last": "proved", "wrong": "refuted"}, report
solvers_stopped()
# Waiting results keep the report's order, whichever finished first.
run = start("--jobs", "3", env={"DELAY_LAST": "1"})
while not pids.read_text():
    time.sleep(0.1)
time.sleep(4)
run.send_signal(signal.SIGTERM)
text, _ = run.communicate(timeout=20)
assert [line.split()[1] for line in text.splitlines() if line.startswith("ok  ")] == ["first", "last", "wrong"], text
solvers_stopped()

# These print only at the end, but a stopped run still closes its report.
for mode in ("--infer", "--suggest", "--coverage"):
    run = start("--report", "json", mode)
    while not pids.read_text():
        time.sleep(0.1)
    time.sleep(3)
    run.send_signal(signal.SIGTERM)
    report = json.loads(run.communicate(timeout=20)[0])
    assert report["partial"] and not report["expectationsMet"], report
    # --infer also selects the unannotated scalar helper.
    if mode == "--coverage":
        assert statuses(report) == {"first": "proved", "last": "proved", "wrong": "refuted"}, report
        assert "lineCoverage" not in report, report
    elif mode == "--infer":
        assert statuses(report) == {
            "first": "proved", "square": "proved", "last": "proved", "wrong": "refuted"}, report
    solvers_stopped()

# Z3 stops with the wrapper that started it.
run = start(solver=nested)
while not pids.read_text():
    time.sleep(0.1)
run.send_signal(signal.SIGTERM)
run.communicate(timeout=20)
solvers_stopped()

# A replay that hangs cannot outlast the budget, and its counterexample stays.
run = start("--only", "wrong", "--replay", "--budget", "4000", env={"DOTNET_STARTUP_HOOKS": str(work / "specs/Specs.dll")})
text, _ = run.communicate(timeout=60)
assert "ok   wrong " in text and "skipped (the run's --budget ended)" in text, text

# With SIGTERM ignored the run still ends instead of waiting forever.
run = start("--report", "json", signals=lambda: signal.signal(signal.SIGTERM, signal.SIG_IGN))
while not pids.read_text():
    time.sleep(0.1)
run.send_signal(signal.SIGTERM)
report = json.loads(run.communicate(timeout=30)[0])
assert report["partial"], report
solvers_stopped()

# F# writes the constructors of its records and unions. They are checked,
# and listed only when asked for.
run = start("--only", ".ctor")
text, _ = run.communicate(timeout=60)
assert run.returncode == 0 and "ok   .ctor (nint 64): proved" in text, text

# A server that outlived its version says what to do.
copy = work / "old-version"
shutil.copytree(tool.parent, copy)
messages = [
    {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-06-18", "capabilities": {},
                                                                    "clientInfo": {"name": "test", "version": "1"}}},
    {"jsonrpc": "2.0", "method": "notifications/initialized"},
    {"jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": {"name": "prove_project", "arguments": {
        "project": str((here / "Specs.fsproj").resolve())}}}]
server = subprocess.Popen(["dotnet", copy / "DotNetProve.dll", "mcp", "--root", here.resolve()],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
try:
    server.stdin.write(json.dumps(messages[0]) + "\n")
    server.stdin.flush()
    server.stdout.readline()
    (copy / "DotNetProve.dll").rename(copy / "Removed.dll")
    for message in messages[1:]:
        server.stdin.write(json.dumps(message) + "\n")
    server.stdin.flush()
    while (answer := json.loads(server.stdout.readline())).get("id") != 2:
        pass
    result = answer["result"]
    assert result["isError"] and "reconnect the dotnet-prove MCP server" in result["content"][0]["text"], answer
finally:
    server.stdin.close()
    server.wait(timeout=15)
print("ok   run budget, results of a stopped run, solver cleanup, generated constructors and an outdated MCP server")
