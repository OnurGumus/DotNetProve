"""Run against real Zero libraries supplied by the caller, using the .NET 11 SDK."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
tool, libs = map(Path, sys.argv[1:])
core = libs / "System.Private.CoreLib.dll"
lib = libs / "BflatLib.dll"
sdks = subprocess.check_output(["dotnet", "--list-sdks"], text=True).splitlines()
sdk = next(line for line in reversed(sdks) if line.startswith("11."))
version, location = sdk.rstrip("]").split(" [")
csc = Path(location) / version / "Roslyn/bincore/csc.dll"

with tempfile.TemporaryDirectory() as tmp:
    target = Path(tmp) / "Loans.dll"
    compile_loans = ["dotnet", csc, "-nologo", "-noconfig", "-nostdlib", "-langversion:preview",
                     "-features:updated-memory-safety-rules", "-unsafe", "-target:library",
                     "-optimize+", f"-out:{target}", f"-r:{core}", f"-r:{lib}", here / "Loans.cs"]
    # Keep every marker supplied by BflatLib, including in builds with
    # only part of the ownership API. Roslyn reports both attribute spellings.
    build = subprocess.run(compile_loans, stdout=subprocess.PIPE, text=True)
    missing = {name for line in build.stdout.splitlines() if "CS0246" in line
               for name in re.findall(r"\b(CheckOwnership|Owned|BorrowedMut|Borrowed)(?:Attribute)?\b", line)}
    if build.returncode and missing:
        source = (here.parents[1] / "annotations/Prove.cs").read_text()
        markers = Path(tmp) / "Markers.cs"
        with markers.open("w") as output:
            print("using System;", file=output)
            for name in sorted(missing):
                declaration = source.index(f"sealed class {name}Attribute")
                start = source.rindex("[AttributeUsage", 0, declaration)
                print(source[start:source.index(";", declaration) + 1], file=output)
        subprocess.run([*compile_loans, markers], check=True)
    else:
        print(build.stdout, end="")
        build.check_returncode()
    run = subprocess.run(["dotnet", tool, target, "--no-neighbours", "--corelib", core,
                          "--ref", lib, "--widths", "32,64", "--report", "json"],
                         stdout=subprocess.PIPE, text=True)

stale = "possible use of an ended mutable loan"
queue = "possible arena escape through a queue element store"
growth = "possible arena escape through ArenaList backing storage"
expected = {
    "ArrayViews": None, "ArrayOverlap": stale,
    "ScopedArena": None, "ScopedArenaStale": stale,
    "ListFresh": None, "ListStale": stale,
    "ArenaFresh": None, "ArenaStale": stale, "ArenaRead": None, "ArenaValues": None,
    "ArenaReadStale": "possible use of a borrow after a write or mutable borrow",
    "SharedWrite": "ArenaList mutation requires exclusive access",
    "Unmarked": "mutable ArenaList span requires exclusive access",
    "ArenaOuterGrowth": growth, "ArenaMixedGrowth": growth, "ArenaOuterHelper": growth,
    "ArenaLocalGrowth": None, "ArenaOuterSet": None, "Append": None,
    "OuterGrowth": None, "OuterList": "possible arena escape through a list element store",
    "LocalQueue": None, "EscapingItem": "possible use after object scope disposal",
    "OuterQueue": queue, "MixedQueue": queue,
}
if run.returncode != 1 or not run.stdout.strip():
    sys.exit(f"Expected an ownership report with negative cases, got exit {run.returncode}")
report = json.loads(run.stdout)
pending = {(name, width): message for name, message in expected.items() for width in (32, 64)}
for row in report["checks"]:
    key = row["method"], row["width"]
    message = pending.pop(key)
    status = "error" if message else "proved"
    if row["status"] != status or (message and not row["message"].startswith("[Ownership] " + message)):
        sys.exit(f"{key}: {row['status']} {row['message']}")
if pending or report["error"]:
    sys.exit(f"missing {list(pending)}, error {report['error']}, exit {run.returncode}")
print(f"Matched {len(expected)} Zero ownership cases at 32 and 64 bits")
