#!/usr/bin/env python3
"""Build the counter tutorial and verify each result with this checkout's prover."""
import json
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
TUTORIAL = ROOT / 'docs/tutorial'
PROVER = ROOT / 'src/DotNetProve/bin/Release/net10.0/DotNetProve.dll'


def snippets(page, lang):
    body = (TUTORIAL / f'{page}.md').read_text(encoding='utf-8')
    return re.findall(rf'^```{lang}\n(.*?)^```$', body, re.M | re.S)


def check(language, fence, filename, method):
    broken, = snippets('find-the-overflow', fence)
    fixed, exact = snippets('fix-the-counter', fence)
    postcondition, = re.findall(r'Contract\.Ensures\(.*', fixed)
    if fixed.count(' + 1') != 1:
        raise SystemExit(f'{language}: expected one postcondition and one increment')
    add_two = fixed.replace(' + 1', ' + 2')
    cases = [
        (broken, 'refuted'),
        (fixed, 'proved'),
        (add_two, 'proved'),
        (add_two.replace(postcondition, exact.strip()), 'refuted'),
        (fixed.replace(postcondition, exact.strip()), 'proved'),
    ]
    with TemporaryDirectory() as folder:
        base = Path(folder)
        subprocess.run(['dotnet', 'new', 'classlib', '-lang', language, '-n', 'Counter',
                        '-f', 'net10.0', '-o', '.', '--no-restore'], cwd=base, check=True)
        project, = base.glob('*.*proj')
        constants, = snippets('index', 'xml')
        xml = project.read_text(encoding='utf-8')
        if '<Nullable>' not in xml:
            constants = '<Nullable>enable</Nullable>\n' + constants
        project.write_text(xml.replace('</PropertyGroup>', constants + '</PropertyGroup>', 1),
                           encoding='utf-8')
        for code, expected in cases:
            (base / filename).write_text(code, encoding='utf-8')
            subprocess.run(['dotnet', 'build', '-c', 'Release', '-v:q'], cwd=base, check=True)
            run = subprocess.run(['dotnet', PROVER, 'bin/Release/net10.0/Counter.dll',
                                  '--report', 'json'], cwd=base, stdout=subprocess.PIPE, text=True)
            checks = json.loads(run.stdout)['checks']
            if (len(checks) != 1 or checks[0]['method'] != method
                    or checks[0]['status'] != expected
                    or run.returncode != int(expected == 'refuted')
                    or (code == broken and '2147483647' not in str(checks[0]['problems']))):
                raise SystemExit(f'{language}: expected {method} {expected}, got {run.stdout}')
            print(f"{language}: {method} (nint {checks[0]['width']}) {expected}", flush=True)


if __name__ == '__main__':
    subprocess.run(['dotnet', 'build', 'src/DotNetProve', '-c', 'Release', '-v:q'], cwd=ROOT, check=True)
    check('C#', 'csharp', 'Class1.cs', 'Next')
    check('F#', 'fsharp', 'Library.fs', 'next')
