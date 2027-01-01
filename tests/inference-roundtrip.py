"""Compile the inferred contracts in fresh projects and prove them without --infer."""
from pathlib import Path
import re
import shutil
import subprocess
import sys

work = Path(sys.argv[1]).resolve()
root = Path(__file__).resolve().parents[1]
for project, ext in [('inference', 'cs'), ('inference-fsharp', 'fs')]:
    fixture = root / 'tests' / project
    dest = work / (project + '-verified')
    dest.mkdir(exist_ok=True)
    report = (work / (project + '.txt')).read_text()
    items = re.findall(r'Verified suggestion for Infer::(\w+)\([^\n]+\n((?: +Contract\..+\n)+)', report)
    assert items and all(name not in ('Impossible', 'NoInputs') for name, _ in items)
    source = (fixture / ('Specs.' + ext)).read_text()
    sections = ['using System;\nusing System.Diagnostics.Contracts;\npublic static class Infer\n{'
                if ext == 'cs' else 'module Infer\nopen System.Diagnostics.Contracts']
    for name, suggestions in items:
        contracts = [line.strip() for line in suggestions.splitlines()]
        if ext == 'cs':
            match = re.search(r'(?:    \[NoOverflow\]\n)?    static \w+ ' + name + r'\([^)]*\)', source)
            body = source[match.end():].strip()
            if body.startswith('=>'):
                statements = ['return ' + body[2:].split(';')[0].strip() + ';']
            else:
                statements = [s.strip() for s in body[1:body.index('}')].strip().splitlines()]
            i = next(i for i, s in enumerate(statements) if not s.startswith('Contract.Requires'))
            statements[i:i] = contracts
            sections += [match.group(), '    {', *('        ' + s for s in statements), '    }']
        else:
            match = re.search(r'(?:\[<NoOverflow>\]\n)?let ' + name + r' [^=]+ = (.+)', source)
            sections += [match.group().rsplit(' = ', 1)[0] + ' =', *('    ' + s for s in contracts), '    ' + match[1]]
    if ext == 'cs':
        sections.append('}')
    (dest / ('Specs.' + ext)).write_text('\n'.join(sections) + '\n')
    proj = 'Specs.' + ext + 'proj'
    (dest / proj).write_text((fixture / proj).read_text().replace('../../annotations/', '../'))
    shutil.copy(root / 'annotations' / ('Prove.' + ext), work)
    out = work / (project + '-compiled')
    subprocess.run(['dotnet', 'build', dest, '-c', 'Release', '-o', out, '-v', 'quiet'], check=True)
    result = subprocess.run(['dotnet', work / 'tool/DotNetProve.dll', out / 'Specs.dll', '--widths', '32,64'],
                            text=True, stdout=subprocess.PIPE)
    assert result.returncode == 0, result.stdout
    for name, _ in items:
        for width in [32, 64]:
            assert f'ok   {name} (nint {width}): proved' in result.stdout, result.stdout
    print(f'ok   {project} round trip ({len(items)} methods, both widths)')

# Ask the prover about its own production code. In this build the compiler
# removes Contract calls and emits checked arithmetic for the helper bodies.
checked = work / 'self-checked'
subprocess.run(['dotnet', 'build', root / 'tests/self/Runtime.csproj', '-c', 'Release',
                '--artifacts-path', work / 'checked-artifacts', '-o', checked,
                '-p:CheckForOverflowUnderflow=true', '-p:OtherFlags=--checked+', '-v', 'quiet'], check=True)
for method, clauses in {
    'Milliseconds': ['Contract.Requires(seconds >= -2147483)'],
    'ComparisonBits': ['Contract.Requires(source < int.MaxValue && target < int.MaxValue);',
                       'Contract.Ensures(Contract.Result<int>() >= source);',
                       'Contract.Ensures(Contract.Result<int>() >= target);']
}.items():
    assembly = 'DotNetProve.Core.dll' if method == 'Milliseconds' else 'Runtime.dll'
    result = subprocess.run(['dotnet', work / 'tool/DotNetProve.dll', checked / assembly,
                             '--infer', '--only', method, '--widths', '32,64', '--report', 'text'],
                            text=True, stdout=subprocess.PIPE)
    assert result.returncode == 1, result.stdout
    for width in [32, 64]:
        assert f'FAIL {method} (nint {width}): overflows' in result.stdout, result.stdout
    for clause in clauses:
        assert [s.strip() for s in result.stdout.splitlines()].count(clause) == 2, result.stdout
print('ok   inference on production helpers (both widths)')
