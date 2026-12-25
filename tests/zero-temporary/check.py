"""Optional integration test against a checked ZeroCSharp SDK with Temporary.Open and Temporary.Delay(int).

Run after dotnet build src/DotNetProve -c Release:
    python3 tests/zero-temporary/check.py /path/to/zero-csharp
"""
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
tool = here.parents[1] / "src/DotNetProve/bin/Release/net10.0/DotNetProve.dll"
zero = Path(sys.argv[1]).resolve()
ref = zero / "sdk/ZeroCSharp.Sdk/payload/ref"
ownership = zero / "scripts/prove/ownership"
version, path = subprocess.check_output(["dotnet", "--list-sdks"], text=True).splitlines()[-1].split(" [")
sdk = Path(path.rstrip("]")) / version
core = ref / "System.Private.CoreLib.dll"
lib = ref / "BflatLib.dll"
fs = [ref / name for name in ("fsharp/System.Runtime.Extensions.dll", "fsharp/FSharp.Core.dll",
                               "FSharp.Control.dll", "FSharp.Printf.dll")]

expired = "possible use after object scope disposal"
moved = "possible use after move"
stored = "possible arena escape through a static field"
unsupported = "skipped: [NoEscape] unsupported request operation "
common = {"CountBeforeClosing": "proved", "CheckLine": "proved", "LateCount": expired,
          "ExpiredLine": expired, "OldDraft": moved}
csharp = dict(common, KeepValue="proved", GrowOutside="proved", LocalBuffer="proved",
              ExpiredList=expired, ExpiredBuffer=expired,
              PublishBuffer="possible arena escape through a queue element store")
fsharp = {name[0].lower() + name[1:]: reason for name, reason in common.items()}
rounds = dict(size="proved", copy="proved", fill="proved", readList="proved", frameRound="proved",
              stash=stored, stashText=stored, choose="proved", stashOnBranch=stored,
              readCell="proved", handoff="proved", afterMove=moved)


def check(work, label, sources, expected, opt="+"):
    dll = work / (label + ".dll")
    is_fs = sources[0].suffix == ".fs"
    if is_fs:
        compiler = [sdk / "FSharp/fsc.dll", "--noframework", "--targetprofile:netcore",
                    "--reflectionfree", "--nowarn:75", "--metadataversion:v4.0.30319"]
        refs = [ref / "fsharp/System.Runtime.dll", lib, *fs]
    else:
        compiler = [sdk / "Roslyn/bincore/csc.dll", "-noconfig", "-nostdlib",
                    "-langversion:preview", "-features:updated-memory-safety-rules"]
        if label == "ExplicitCS":
            compiler.append("-unsafe")
        refs = [core, lib]
    prefix = "--" if is_fs else "-"
    flags = [prefix + flag for flag in ("nologo", "target:library", "optimize" + opt, f"out:{dll}")]
    build = ["dotnet", *compiler, *flags, *[f"-r:{r}" for r in refs]]
    subprocess.run([*build, *sources], check=True)
    cmd = ["dotnet", tool, dll, "--no-neighbours", "--corelib", core, "--ref", lib,
           "--widths", "32,64", "--report", "json"]
    if is_fs:
        for assembly in fs:
            cmd.extend(["--ref", assembly])
    result = subprocess.run(cmd, stdout=subprocess.PIPE, text=True)
    # Each assembly includes deliberate violations. Require each named verdict,
    # including both widths, even when other methods also fail.
    if result.returncode != 1:
        raise SystemExit(f"{label}: unexpected prover exit {result.returncode}\n{result.stdout[:500]}")
    checks = json.loads(result.stdout)["checks"]
    for name, reason in expected.items():
        status = "proved" if reason == "proved" else "error"
        if reason.startswith(unsupported):
            status = "skipped"
        for width in (32, 64):
            rows = [r for r in checks if r["method"] == name and r["width"] == width]
            if len(rows) != 1 or rows[0]["status"] != status or reason not in rows[0]["message"]:
                raise SystemExit(f"{label}: {name} at {width} expected {reason}, got {rows}")
    if expected is rounds:
        # Discovery should offer NoEscape only for the safe, unannotated case.
        plain = work / "Plain.fs"
        plain.write_text(sources[0].read_text().replace("[<NoEscape>]", ""))
        subprocess.run([*build, plain], check=True)
        for name in ("frameRound", "stashText", "choose", "stashOnBranch"):
            output = subprocess.check_output([*cmd, "--only", name, "--suggest",
                                              "--suggest-budget", "5000"], text=True)
            methods = json.loads(output)["discovery"]["methods"]
            offered = any(m["name"] == name and "[<NoEscape>]" in m["suggestions"] for m in methods)
            if offered != (name in ("frameRound", "choose")):
                raise SystemExit(f"{label}: unexpected NoEscape suggestion for {name}: {methods}")
    print(f"ok   {label}: {len(expected)} verdicts at 32 and 64 bits")


with tempfile.TemporaryDirectory() as folder:
    work = Path(folder)
    for language, names, expected in (("CS", ["Ownership.cs", "Collections.cs"], csharp),
                                      ("FS", ["Ownership.fs"], fsharp)):
        files = [ownership / name for name in names]
        check(work, "Explicit" + language, files, expected)
        converted = []
        count = 0
        for source in files:
            target = work / source.name
            text, edits = re.subn(r"\b(?:lunch|arena)\.OpenObjectScope\(\)", "Temporary.Open()",
                                  source.read_text())
            if language == "CS":
                # Keep the braces and compile without the unsafe switch.
                text = re.sub(r"\bunsafe\s*(?=\{)", "", text)
            target.write_text(text)
            count += edits
            converted.append(target)
        if count != len(expected):
            raise SystemExit(f"{language}: converted {count} sites, expected {len(expected)}")
        check(work, "Temporary" + language, converted, expected)
    for opt in ("+", "-"):
        check(work, "Rounds" + opt, [here / "Rounds.fs"], rounds, opt)
        unjoined = "possible unjoined request task"
        registration = unsupported + "Temporary/DelayAwaitable::"
        cases = dict(Count="proved", Publish=stored, Drop=unjoined, Later=unjoined,
                     Echo="proved", Leak=stored, Register=registration + "OnCompleted",
                     Untracked=unsupported + "System.Threading.Tasks.Task::Delay(Int32)")
        check(work, "RequestsCS" + opt, [here / "Requests.cs"], cases, opt)
        fs_cases = {name.lower(): reason for name, reason in cases.items()}
        fs_cases["register"] = registration + "UnsafeOnCompleted"
        check(work, "RequestsFS" + opt, [here / "Requests.fs"], fs_cases, opt)
