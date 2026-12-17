"""Compare induction with native execution of all reachable edges. Replay every refutation."""
from pathlib import Path
import json
import re
import shutil
import subprocess
import sys

work = Path(sys.argv[1]).resolve()
tests = Path(__file__).resolve().parent


def compare(ext, methods, states, commands):
    project = work / ('workflow-exhaustive-' + ext)
    project.mkdir(exist_ok=True)
    source = 'Orders.' + ext
    shutil.copyfile(tests / 'workflow-exhaustive' / source, project / source)
    shutil.copyfile(tests.parent / 'annotations' / ('Prove.' + ext), project / ('Prove.' + ext))
    (project / ('Specs.' + ext + 'proj')).write_text(f'''<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net10.0</TargetFramework>
    <OutputType>Exe</OutputType>
    <EnableDefaultCompileItems>false</EnableDefaultCompileItems>
    <DefineConstants>$(DefineConstants);CONTRACTS_FULL</DefineConstants>
  </PropertyGroup>
  <ItemGroup>
    <Compile Include="Prove.{ext}" />
    <Compile Include="{source}" />
  </ItemGroup>
</Project>''')
    out = project / 'bin/Release/net10.0'
    subprocess.run(['dotnet', 'build', project, '-c', 'Release', '-v:q'], check=True, timeout=120)
    dll = out / 'Specs.dll'
    rows = subprocess.check_output(['dotnet', dll], text=True, timeout=30).splitlines()
    edges = {}
    failures = set()
    for row in rows:
        src, cmd, dst, *results = row.split('|')
        assert len(results) == len(methods) and (src, cmd) not in edges, row
        failed = {m for m, result in zip(methods, results) if result.lower() == 'false'}
        failures.update(failed)
        edges[src, cmd] = dst, failed
    seed = rows[0].split('|')[0]
    assert len({s for s, _ in edges}) == states and len(edges) == states * commands, len(edges)
    proc = subprocess.run(['dotnet', work / 'tool/DotNetProve.dll', dll, '--infer',
                           '--report', 'json', '--widths', '32,64'],
                          capture_output=True, text=True, timeout=90)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    checks = json.loads(proc.stdout)['checks']
    assert sorted((c['method'], c['width']) for c in checks) == sorted(
        (m, w) for m in methods for w in (32, 64)), checks
    for check in checks:
        name = check['method']
        if name not in failures:
            assert check['status'] == 'proved' and not check['problems'], check
            if ext == 'cs':
                # Copying Id into _Id preserves neither field.
                assert 'preserve' not in check['message'], check
            continue
        assert check['status'] == 'refuted' and check['problems'], check
        for problem in check['problems']:
            trace, = problem['counterexample']
            history = re.search(r'history = \[(.+?)\]', trace).group(1)
            state = seed
            for cmd in history.split(', '):
                state, failed = edges[state, cmd]
            assert name in failed, (check, history, failed)
    print(f'ok   {ext} exhaustive execution of {len(edges)} edges, {len(methods)} rules at both widths')


compare('cs', ['Bounded', 'Strict', 'Copies', 'Preserves', 'BadHelper'], 16, 256)
compare('fs', ['paidFirst', 'shippedFirst', 'positive', 'strict', 'keepsAmount'], 13, 258)
