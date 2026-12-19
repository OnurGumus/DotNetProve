"""Run ordinary C# examples and require actual proofs at both widths."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

here = Path(__file__).resolve().parent
root = here.parents[1]
tool = root / 'src/DotNetProve/bin/Release/net10.0/DotNetProve.dll'
projects = {p.parent.name: p.parent for p in here.glob('*/Program.cs')}


def build(project, config):
    subprocess.run(['dotnet', 'build', project, '-c', config, '-v', 'quiet', '--nologo'], check=True)


def check(project):
    name = project.name
    print(f'Checking {name}', flush=True)
    build(project, 'Release')
    subprocess.run(['dotnet', project / f'bin/Release/net10.0/{name}.dll'], check=True)
    build(project, 'Proof')
    result = subprocess.run(['dotnet', tool, project / f'bin/Proof/net10.0/{name}.dll',
                             '--widths', '32,64', '--z3', os.getenv('Z3', 'z3'), '--report', 'json'],
                            stdout=subprocess.PIPE, text=True)
    report = json.loads(result.stdout)
    checks = report['checks']
    methods = re.findall(r'\[Prove\b[^\]]*\]\s+static (?:void|bool) (\w+)\(', (project / 'Proof.cs').read_text())
    missing = {(m, w) for m in methods for w in (32, 64)} - {(c['method'], c['width']) for c in checks}
    failures = [c for c in checks if c['status'] != 'proved' or c['diagnostics'] or c['expectedFailure']]
    if result.returncode or report.get('error') or not methods or missing or failures:
        raise SystemExit(f'{name} failed, missing {missing}\n{result.stdout}')
    print(f'{name} proved at both widths — {", ".join(methods)}', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('examples', nargs='*', help='Project names, or omit to check all examples')
    names = parser.parse_args().examples or sorted(projects)
    if not projects or set(names) - projects.keys():
        parser.error('Available projects — ' + ', '.join(sorted(projects)))
    build(root / 'src/DotNetProve', 'Release')
    for name in names:
        check(projects[name])
