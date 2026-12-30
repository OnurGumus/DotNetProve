"""Usage: python3 tests/zero-algorithms/check.py [--spans] DotNetProve.dll ZERO_LIB_DIR"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
spans_only = "--spans" in sys.argv
if spans_only:
    sys.argv.remove("--spans")
tool, libs = map(Path, sys.argv[1:])
core = libs / "System.Private.CoreLib.dll"
lib = libs / "BflatLib.dll"
sdks = subprocess.check_output(["dotnet", "--list-sdks"], text=True).splitlines()
sdk = next(line for line in reversed(sdks) if line.startswith("11."))
version, location = sdk.rstrip("]").split(" [")
csc = Path(location) / version / "Roslyn/bincore/csc.dll"

with tempfile.TemporaryDirectory() as tmp:
    target = Path(tmp) / "Checks.dll"
    subprocess.run(["dotnet", csc, "-nologo", "-noconfig", "-nostdlib", "-define:ZERO", "-langversion:preview",
                    "-features:updated-memory-safety-rules", "-unsafe", "-target:library",
                    "-define:CONTRACTS_FULL", "-nullable:enable", "-optimize+", f"-out:{target}", f"-r:{core}", f"-r:{lib}",
                    here / "Spans.cs", *([] if spans_only else [here / "Checks.cs", here / "Sequences.cs"]), here.parents[1] / "annotations/Prove.cs"], check=True)
    run = subprocess.run(["dotnet", tool, target, "--corelib", core, "--ref", lib,
                          "--no-neighbours", "--widths", "32,64", "--report", "json"],
                         stdout=subprocess.PIPE, text=True)
    report = json.loads(run.stdout)
    for c in report["checks"]:
        print(c["method"], c["width"], c["status"], c["message"])
    expected = {"SpanLength", "SpanChar", "ByteIndexOf", "RoByteIndexOf",
                "CombineParts", "PathContents", "Root", "Empty"}
    mutations = {"WrongPath", "LastMatch"}
    if not spans_only:
        expected.update({"CopiesCharacters", "SliceCounts", "IntegerQueries", "Rows", "ReadOnlyLoop",
                         "EmptyCopyIdentity", "NullCopyIdentity", "EmptyRangeIdentity", "SortedCopy", "PairedSort", "DeleteMiddle", "Coordinates"})
        mutations.update({"MutatedCopyChangesSource", "RepeatedNeedlesCountTwice", "WrongMaximum",
                          "LoopChangesArray", "EmptyCopyAllocates", "EmptyCopyIsInterned", "WrongDigit", "RepeatOnce"})
    want = {(name, width, "proved" if name in expected else "refuted")
            for name in expected | mutations for width in (32, 64)}
    got = {(c["method"], c["width"], c["status"]) for c in report["checks"]}
    if run.returncode or not report["expectationsMet"] or got != want or len(report["checks"]) != len(want):
        raise SystemExit(report["error"] or 1)

    # A local type with the same name cannot use the Zero library model.
    subprocess.run(["dotnet", csc, "-nologo", "-noconfig", "-nostdlib", "-define:ZERO", "-langversion:preview",
                    "-features:updated-memory-safety-rules", "-unsafe", "-target:library",
                    "-nullable:enable", "-optimize+", f"-out:{target}", f"-r:{core}", f"-r:{lib}",
                    here / "Lookalike.cs", here.parents[1] / "annotations/Prove.cs"], check=True)
    subprocess.run(["dotnet", tool, target, "--corelib", core, "--no-neighbours", "--ref", lib,
                    "--widths", "32,64"], check=True)
