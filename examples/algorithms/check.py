"""Run C# or F# examples and require actual proofs at both widths."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
root = here.parents[1]
tool = root / 'src/DotNetProve/bin/Release/net10.0/DotNetProve.dll'
projects = {p.parent.name: p.parent for p in here.glob('*/Program.cs')}


def build(project, config, *options):
    subprocess.run(['dotnet', 'build', project, '-c', config, '-v', 'quiet', '--nologo', *options], check=True)


def check_solution_text(source, text):
    for number, line in enumerate(text.splitlines(), 1):
        if re.search(r'^\s*#\s*(if|elif|else|endif|define|undef)\b|\b(Prove|LoopProof|PROOF|CONTRACTS_FULL|Contract)\b',
                     line.split('//', 1)[0]):
            raise SystemExit(f'{source}:{number} keep proof code and conditional compilation out of the solution')


def check_solution_sources(project):
    for extension in ('cs', 'fs'):
        # Include implementations named after the type (e.g. Trie.cs)
        # and check helper files as well as the main solution.
        sources = [p for p in project.glob(f'*.{extension}') if p.stem not in ('Program', 'Proof')]
        if not sources:
            raise SystemExit(f'Missing {extension} solution in {project}')
        for source in sources:
            check_solution_text(source, source.read_text())


def proof_methods(project):
    return re.findall(r'\[Prove\b[^\]]*\]\s+static (?:void|bool) (\w+)\(', (project / 'Proof.cs').read_text())


def verify(project, assembly, widths, *options, method=None):
    if method:
        options = (*options, '--only', method)
    result = subprocess.run(['dotnet', tool, assembly, '--widths', ','.join(map(str, widths)),
                             *options, '--z3', os.getenv('Z3', 'z3'), '--report', 'json'],
                            stdout=subprocess.PIPE, text=True)
    report = json.loads(result.stdout)
    checks = report['checks']
    methods = [method] if method else proof_methods(project)
    expected = {(m, w) for m in methods for w in widths}
    # Follow the actual proof graph from each selected root. A lemma can
    # call another lemma or itself. An unrelated cycle is not a companion.
    prefix = f'LeetCode.{project.name}.' if method else 'Proof::'
    by_key = {(c['signature'], c['width']): c for c in checks}
    pending = [c for c in checks if c['method'] in methods]
    dependencies = set()
    while pending:
        caller = pending.pop()
        for signature in caller['dependencies']:
            key = (signature, caller['width'])
            if signature.startswith(prefix) and key not in dependencies:
                dependencies.add(key)
                if key in by_key:
                    pending.append(by_key[key])

    def companion(c):
        if c['method'] == '.ctor' and c['signature'].startswith(prefix):
            return True
        return c['method'] != method and (c['signature'], c['width']) in dependencies

    named = [c for c in checks if not method or not companion(c)]
    actual = {(c['method'], c['width']) for c in named}
    missing = (expected - actual) | (dependencies - {(c['signature'], c['width']) for c in checks})
    failures = [c for c in checks if c['status'] != 'proved' or c['diagnostics'] or c['expectedFailure']]
    if result.returncode or report.get('error') or not methods or missing or failures or (
            method and (actual != expected or len(named) != len(expected))):
        raise SystemExit(f'{project.name} failed, missing {missing}\n{result.stdout}')
    if method:
        # A proof already checked as a dependency at both widths needs
        # no second solver run. Only count the example's own proof module.
        methods += [name for name in proof_methods(project) if name != method and
                    all(sum(c['signature'].startswith(prefix + 'Proof::' + name + '(') and
                            c['width'] == w for c in checks) == 1 for w in widths)]
    print(f'{project.name} proved at {", ".join(map(str, widths))} bits — {", ".join(methods)}', flush=True)
    return set(methods)


def check(project):
    name = project.name
    build(project, 'Release')
    subprocess.run(['dotnet', project / f'bin/Release/net10.0/{name}.dll'], check=True)
    build(project, 'Proof')
    verify(project, project / f'bin/Proof/net10.0/{name}.dll', (32, 64))


def check_fsharp(project):
    # Compile the same runtime harness against the F# namespace. Each
    # executable has a distinct name to prevent reusing a stale harness.
    folder = here / 'FSharp'
    name = project.name
    build(folder / 'Runtime', 'Release', f'-p:Example={name}')
    subprocess.run(['dotnet', folder / f'Runtime/bin/Release/net10.0/{name}Tests.dll'], check=True)
    methods = proof_methods(project)
    twins = re.findall(r'\[<Prove\b[^>]*>\]\s+let (?:rec )?(\w+)\b', (project / 'Proof.fs').read_text())
    if not methods or sorted(twins) != sorted(methods):
        raise SystemExit(f'{name} proof names differ. C# {methods}, F# {twins}')
    checked = set()
    for method in methods:
        if method not in checked:
            checked.update(verify(project, folder / 'bin/Proof/net10.0/LeetCode.dll', (32, 64), method=method))


def check_zero(project, run):
    # Keep the Zero SDK and native build outputs outside the .NET projects.
    with tempfile.TemporaryDirectory(prefix='prove-zero-') as folder:
        work = Path(folder)
        for source in project.glob('*.cs'):
            shutil.copy(source, work)
        (work / 'Imports.cs').write_text('global using System;\nglobal using System.Collections.Generic;\n'
                                         'global using System.Linq;\n')
        sdk = os.getenv('ZERO_SDK_VERSION', '0.25.0')
        if not re.fullmatch(r'[0-9]+\.[0-9]+\.[0-9]+(?:-[A-Za-z0-9.-]+)?', sdk):
            raise SystemExit('Expected a Zero SDK version such as 0.27.0')
        (work / f'{project.name}.csproj').write_text(f'''<Project Sdk="ZeroCSharp.Sdk/{sdk}">
  <PropertyGroup>
    <Nullable>enable</Nullable>
    <OutputType>Exe</OutputType>
  </PropertyGroup>
  <PropertyGroup Condition="'$(Configuration)' == 'Proof'">
    <OutputType>Library</OutputType>
    <DefineConstants>$(DefineConstants);PROOF;CONTRACTS_FULL</DefineConstants>
  </PropertyGroup>
  <ItemGroup Condition="'$(Configuration)' == 'Proof'">
    <Compile Remove="Program.cs" />
  </ItemGroup>
</Project>''')
        if run:
            subprocess.run(['dotnet', 'run', '-c', 'Release', '--disable-build-servers'], cwd=work, check=True)
        shutil.copy(root / 'annotations/Prove.cs', work)
        output = subprocess.check_output(['dotnet', 'build', '-c', 'Proof', '-t:Build', '--disable-build-servers',
                                          '-getProperty:ZeroRefDir,TargetPath'], cwd=work, text=True)
        props = json.loads(output)['Properties']
        refs = Path(props['ZeroRefDir'])
        for width, core in [(64, refs), (32, refs.parent / 'native/wasm')]:
            verify(project, props['TargetPath'], (width,), '--corelib', core / 'System.Private.CoreLib.dll',
                   '--no-neighbours', '--ref', refs / 'BflatLib.dll')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('examples', nargs='*', help='Project names, defaulting to all .NET or the five Zero examples')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--leetcode', action='store_true', help='Run and prove the C# LeetCode examples')
    mode.add_argument('--fsharp', action='store_true', help='Run and prove the F# LeetCode examples')
    mode.add_argument('--zero', action='store_true', help='Run natively and prove with Zero C#')
    mode.add_argument('--zero-proof', action='store_true', help='Only check the Zero C# proofs')
    args = parser.parse_args()
    for project in projects.values():
        if (project / 'Proof.fs').exists():
            check_solution_sources(project)
    zero = args.zero or args.zero_proof
    names = args.examples or (['TwoSum', 'MergeSortedArray', 'RemoveDuplicates', 'NumberOfIslands', 'Trie']
                              if zero else sorted(projects))
    if args.fsharp or args.leetcode:
        available = {n for n, p in projects.items() if (p / 'Solution.fs').exists() or (p / 'Proof.fs').exists()}
        names = args.examples or sorted(available)
        if not names or set(names) - available:
            parser.error('Available LeetCode examples — ' + ', '.join(sorted(available)))
    if not projects or set(names) - projects.keys():
        parser.error('Available projects — ' + ', '.join(sorted(projects)))
    build(root / 'src/DotNetProve', 'Release')
    if args.fsharp:
        build(here / 'FSharp/LeetCode.fsproj', 'Proof')
    for name in names:
        print(f'Checking {name}', flush=True)
        if args.fsharp:
            check_fsharp(projects[name])
        elif zero:
            check_zero(projects[name], args.zero)
        else:
            check(projects[name])
