"""Run ordinary C# examples and require actual proofs at both widths."""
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


def build(project, config):
    subprocess.run(['dotnet', 'build', project, '-c', config, '-v', 'quiet', '--nologo'], check=True)


def verify(project, assembly, widths, *options):
    result = subprocess.run(['dotnet', tool, assembly, '--widths', ','.join(map(str, widths)),
                             *options, '--z3', os.getenv('Z3', 'z3'), '--report', 'json'],
                            stdout=subprocess.PIPE, text=True)
    report = json.loads(result.stdout)
    checks = report['checks']
    methods = re.findall(r'\[Prove\b[^\]]*\]\s+static (?:void|bool) (\w+)\(', (project / 'Proof.cs').read_text())
    missing = {(m, w) for m in methods for w in widths} - {(c['method'], c['width']) for c in checks}
    failures = [c for c in checks if c['status'] != 'proved' or c['diagnostics'] or c['expectedFailure']]
    if result.returncode or report.get('error') or not methods or missing or failures:
        raise SystemExit(f'{project.name} failed, missing {missing}\n{result.stdout}')
    print(f'{project.name} proved at {", ".join(map(str, widths))} bits — {", ".join(methods)}', flush=True)


def check(project):
    name = project.name
    build(project, 'Release')
    subprocess.run(['dotnet', project / f'bin/Release/net10.0/{name}.dll'], check=True)
    build(project, 'Proof')
    verify(project, project / f'bin/Proof/net10.0/{name}.dll', (32, 64))


def check_zero(project, run):
    # Keep the Zero SDK and native build outputs outside the .NET projects.
    with tempfile.TemporaryDirectory(prefix='prove-zero-') as folder:
        work = Path(folder)
        for source in project.glob('*.cs'):
            shutil.copy(source, work)
        (work / 'Imports.cs').write_text('global using System;\nglobal using System.Collections.Generic;\n'
                                         'global using System.Linq;\n')
        (work / f'{project.name}.csproj').write_text('''<Project Sdk="ZeroCSharp.Sdk/0.25.0">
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
    mode.add_argument('--zero', action='store_true', help='Run natively and prove with Zero C#')
    mode.add_argument('--zero-proof', action='store_true', help='Only check the Zero C# proofs')
    args = parser.parse_args()
    zero = args.zero or args.zero_proof
    names = args.examples or (['TwoSum', 'MergeSortedArray', 'RemoveDuplicates', 'NumberOfIslands', 'Trie']
                              if zero else sorted(projects))
    if not projects or set(names) - projects.keys():
        parser.error('Available projects — ' + ', '.join(sorted(projects)))
    build(root / 'src/DotNetProve', 'Release')
    for name in names:
        print(f'Checking {name}', flush=True)
        if zero:
            check_zero(projects[name], args.zero)
        else:
            check(projects[name])
