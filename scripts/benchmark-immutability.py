"""Compare two local prover builds on identical Release assemblies (macOS/Linux).

Build src/DotNetProve, tests/immutability, tests/immutability-fsharp and
tests/fsharp with dotnet build -c Release. Set Z3 or put z3 on PATH, then run

    python3 scripts/benchmark-immutability.py /path/to/baseline/DotNetProve.dll

Use --bindings for the branch, closure and unchanged-binding comparison.
Use --assembly PATH [--only NAME] for an external control assembly.
Both modes require the two builds to produce the same proof verdicts.

The met column includes expected counterexamples and skips. A build can
discover additional checks or stop earlier on unsupported IL. Compare the
control row for the same work. Peak RSS covers the prover process only.
"""

import argparse
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
RELEASE = Path("bin/Release/net10.0")
CASES = [
    ("C#", "immutability", []),
    ("F#", "immutability-fsharp", []),
    ("let", "immutability-fsharp", ["--only", "fixedBinding"]),
    ("let mutable", "immutability-fsharp", ["--only", "neverRebound"]),
]
BINDINGS = [
    (name, "immutability-fsharp", ["--only", name])
    for name in ("branchAliases", "fixedBinding", "neverRebound", "captureAlias")
]
CONTROL = ("control", "fsharp", ["--only", "preservesRequest"])


def measure(tool, dll, options, env):
    # Use a fresh process per sample. wait4 gives an independent high-water mark.
    cmd = ["dotnet", tool, dll, "--report", "json", "--widths", "64", "--jobs", "1", *options]
    with tempfile.TemporaryFile() as report:
        start = time.perf_counter()
        with subprocess.Popen(cmd, env=env, stdout=report) as proc:
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.perf_counter() - start
        report.seek(0)
        result = json.load(report)
    if proc.returncode not in (0, 1) or result["error"] or not result["checks"]:
        raise RuntimeError(f"Failed to measure {cmd}")
    verdicts = [(c["signature"], c["status"], c["expectationMet"]) for c in result["checks"]]
    rss = usage.ru_maxrss / (1024 ** 2 if sys.platform == "darwin" else 1024)
    return verdicts, elapsed * 1000, rss


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path, help="Earlier DotNetProve.dll with its dependencies")
    parser.add_argument("--current", type=Path, default=ROOT / "src/DotNetProve" / RELEASE / "DotNetProve.dll")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--assembly", type=Path, help="Compare matching verdicts on a control assembly")
    parser.add_argument("--only", help="Select one method in the control assembly")
    mode.add_argument("--bindings", action="store_true", help="Focus on stable bindings and aliasing")
    parser.add_argument("--runs", type=int, default=5)
    args = parser.parse_args()
    if args.only and not args.assembly:
        parser.error("--only requires --assembly")
    solver = shutil.which(os.getenv("Z3") or "z3")
    if not solver or args.runs < 1:
        parser.error("Set Z3 to a solver executable and use a positive run count")
    env = dict(os.environ, Z3=solver)
    for key in ["DOTNETPROVE_CACHE_FILE", "PROVE_KEEP", "PROVE_ONLY", "PROVE_WIDTHS"]:
        env.pop(key, None)
    tools = {"baseline": args.baseline, "current": args.current}
    with tempfile.TemporaryDirectory() as folder:
        # Count actual interactive SMT requests in a separate untimed pass.
        proxy = Path(folder) / "z3"
        trace = Path(folder) / "requests"
        proxy.write_text('#!/bin/sh\n[ "$1" = -in ] || exit 2\ntee -a "$TRACE" | "$REAL_Z3" "$@"\n')
        proxy.chmod(0o700)
        print("case,tool,met,checks,queries,median_ms,median_peak_MiB")
        if args.assembly:
            options = ["--only", args.only] if args.only else []
            cases = [(args.only or args.assembly.stem, args.assembly, options)]
        else:
            projects = BINDINGS if args.bindings else CASES
            cases = [(name, ROOT / "tests" / project / RELEASE / "Specs.dll", opts)
                     for name, project, opts in [*projects, CONTROL]]
        for case, dll, opts in cases:
            samples = {key: [] for key in tools}
            for i in range(args.runs):
                for key in (tools if i % 2 == 0 else reversed(tools)):
                    samples[key].append(measure(tools[key], dll, opts, env))
            if (args.bindings or args.assembly) and samples["baseline"][0][0] != samples["current"][0][0]:
                raise RuntimeError(f"Verdicts differ between builds for {case}")
            for key, rows in samples.items():
                trace.write_text("")
                traced = dict(env, Z3=str(proxy), TRACE=str(trace), REAL_Z3=solver)
                verdicts, _, _ = measure(tools[key], dll, opts, traced)
                if any(row[0] != verdicts for row in rows):
                    raise RuntimeError(f"Inconsistent verdicts in {case} ({key})")
                queries = trace.read_text().count("(check-sat")
                if not queries:
                    raise RuntimeError("No SMT queries captured")
                met = sum(ok for _, _, ok in verdicts)
                ms, mib = (statistics.median(row[j] for row in rows) for j in (1, 2))
                print(f"{case},{key},{met},{len(verdicts)},{queries},{ms:.1f},{mib:.1f}", flush=True)
                if key == "current" and met != len(verdicts):
                    raise RuntimeError("Unexpected proof results in current build")


if __name__ == "__main__":
    main()
