"""Recheck the FCQRS document example and two deliberate faults in temporary copies."""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
root = here.parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("fcqrs", type=Path, nargs="?", default=root.parent / "FCQRS")
parser.add_argument("--save-model", type=Path, help="Keep the verified original assembly for benchmarking")
args = parser.parse_args()
fcqrs = args.fcqrs.resolve()
sample = fcqrs / "samples/getting-started-fsharp"
lib = sample / "bin/Release/net10.0"
if not (lib / "FCQRS.dll").exists():
    sys.exit(f"Build the trusted sample first with dotnet build {sample} -c Release")

system = {"Darwin": "osx", "Linux": "linux", "Windows": "win"}[platform.system()]
arch = "arm64" if platform.machine().lower() in ("arm64", "aarch64") else "x64"
solver = root / "z3" / f"{system}-{arch}" / ("z3.exe" if system == "win" else "z3")
env = dict(os.environ, DOTNETPROVE_EDITOR="1", Z3=os.environ.get("Z3", str(solver)))


def run(*args, code=0):
    p = subprocess.run(["dotnet", *args], env=env, text=True, stdout=subprocess.PIPE, timeout=180)
    if p.returncode != code:
        raise RuntimeError(f"{args} returned {p.returncode}\n{p.stdout}")
    return p.stdout


def rows(output, prefix):
    return [json.loads(line[len(prefix):]) for line in output.splitlines() if line.startswith(prefix)]


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"Sample changed, review mutation of {old!r}")
    return source.replace(old, new)


def build(project):
    run("build", project, "-c", "Release", "-o", project / "out", "-p:NuGetAudit=false", "-v:q")
    return project / "out/Specs.dll"


def extract(folder, source, *history):
    folder.mkdir(exist_ok=True)
    (folder / "Document.fs").write_text(source)
    shutil.copy(here / "Extract.fsx", folder)
    return run("fsi", f"--lib:{lib}", "--exec", folder / "Extract.fsx", *history)


source = (sample / "Document.fs").read_text()
guard = "FinishPublication(slug, result), Some document, Some(WaitingForSlug current)"
retry = "when slug = current && result = previous ->\n        PublicationFinished(document.Id, slug, result) |> "
variants = {
    "original": source,
    "wrong-slug": replace_once(source, guard + " when slug = current ->", guard + " ->"),
    "duplicate": replace_once(source, retry + "DeferEvent", retry + "PersistEvent"),
}
project = (root / "tests/histories-records/Specs.fsproj").read_text()
project = project.replace("../../annotations/", (root / "annotations").as_posix() + "/").replace("Orders.fs", "Model.fs")
options = ["--widths", "32,64", "--report", "msbuild"]
with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    run("build", root / "src/DotNetProve", "-c", "Release", "-o", work / "tool", "-v:q", "-p:NuGetAudit=false")
    tool = work / "tool/DotNetProve.dll"
    for variant, document in variants.items():
        folder = work / variant
        print(variant, flush=True)
        model = extract(folder, document)
        (folder / "Specs.fsproj").write_text(project)
        fs = folder / "Model.fs"
        if variant == "original":
            original = model
            fs.write_text(model)
            output = run(tool, build(folder), *options, "--only", "apply", "--suggest", "--suggest-specs",
                         "--suggest-initial", "Missing", "--suggest-budget", "15000")
            report, = rows(output, "PROVE_SUGGEST ")
            specs = [a["spec"] for a in report["advice"] if a["level"] == "Invariant"]
            if len(specs) != 29 or any(a["level"] == "Incomplete" for a in report["advice"]):
                raise RuntimeError(output)
        if variant == "duplicate" and model.split("let writesCompletion")[0] != original.split("let writesCompletion")[0]:
            raise RuntimeError("The duplicate changed the phase graph")

        # Freeze the original suggestions. Rediscovery on a mutant could drop a broken rule.
        fs.write_text(model + "\n\n".join(specs) + "\n")
        output = run(tool, build(folder), *options, code=int(variant != "original"))
        checks = rows(output, "PROVE_EDITOR ")
        if any(not c["proved"] for c in checks if c["name"] == ".ctor"):
            raise RuntimeError(output)
        checks = [c for c in checks if c["name"] != ".ctor"]
        names = set(re.findall(r"^let (\w+) ", "\n".join(specs), re.M)) | {"completionOnlyWhileWaiting"}
        expected = {(name, width) for name in names for width in (32, 64)}
        if len(checks) != len(expected) or {(c["name"], c["width"]) for c in checks} != expected:
            raise RuntimeError(output)
        failures = {}
        for c in checks:
            if c["proved"] and c["result"] == "proved (all finite histories)":
                continue
            witness = re.search(r"history = \[([^]]+)\]", c["result"])
            if c["proved"] or not witness:
                raise RuntimeError(output)
            failures[c["name"], c["width"]] = witness[1].split(", ")
        broken = {
            "original": set(),
            "wrong-slug": {f"apply{result}{slug}{rule}{slug}" for result in ("Published", "Rejected")
                           for slug in "AB" for rule in ("OnlyFromWaiting", "RequiresPublish")},
            "duplicate": {"completionOnlyWhileWaiting"},
        }[variant]
        if set(failures) != {(name, w) for name in broken for w in (32, 64)}:
            raise RuntimeError(output)
        print(f"{len(names) - len(broken)} proved, {len(broken)} refuted at each width", flush=True)
        if variant == "original" and args.save_model:
            with args.save_model.open("xb") as destination:
                destination.write((folder / "out/Specs.dll").read_bytes())
        if broken:
            history = failures[sorted(broken)[0], 32]
            for label in ("original", variant):
                print(f"Replaying on {label}", flush=True)
                extract(work / label, variants[label], *history)
