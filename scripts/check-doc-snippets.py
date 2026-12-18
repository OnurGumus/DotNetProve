#!/usr/bin/env python3
"""Build the tutorial and task guides and verify results with this checkout's prover."""
import json
import re
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
TUTORIAL = ROOT / 'docs/tutorial'
GUIDES = ROOT / 'docs/how-to'
PROVER = ROOT / 'src/DotNetProve/bin/Release/net10.0/DotNetProve.dll'


def snippets(page, lang, directory=TUTORIAL):
    body = (directory / f'{page}.md').read_text(encoding='utf-8')
    return re.findall(rf'^```{lang}\n(.*?)^```$', body, re.M | re.S)


def create_project(base, language, name, settings):
    subprocess.run(['dotnet', 'new', 'classlib', '-lang', language, '-n', name,
                    '-f', 'net10.0', '-o', '.', '--no-restore'], cwd=base, check=True)
    project, = base.glob('*.*proj')
    xml = project.read_text(encoding='utf-8')
    if '<Nullable>' not in settings:
        settings = '<Nullable>enable</Nullable>\n' + settings
    xml = xml.replace('<Nullable>enable</Nullable>', '')
    xml = xml.replace('</PropertyGroup>', settings + '</PropertyGroup>', 1)
    if name == 'Specs':
        annotation = 'Prove.fs' if language == 'F#' else 'Prove.cs'
        shutil.copy(ROOT / 'annotations' / annotation, base)
        if language == 'F#':
            entry = '<Compile Include="Library.fs"'
            xml = xml.replace(entry, '<Compile Include="Prove.fs" />\n    ' + entry)
    project.write_text(xml, encoding='utf-8')


def build(base, filename, code):
    (base / filename).write_text(code, encoding='utf-8')
    subprocess.run(['dotnet', 'build', '-c', 'Release', '-v:q'], cwd=base, check=True)


def verify(base, name, method, expected, evidence='', *, only=False):
    args = ['dotnet', PROVER, f'bin/Release/net10.0/{name}.dll', '--report', 'json']
    if only:
        args.extend(['--only', method])
    run = subprocess.run(args, cwd=base, stdout=subprocess.PIPE, text=True)
    checks = json.loads(run.stdout)['checks']
    # A contracted helper and its constructor can also appear under --only.
    targets = [c for c in checks if c['method'] == method]
    if len(targets) != 1:
        raise SystemExit(f'{method}: expected one matching check, got {run.stdout}')
    target, = targets
    if (target['status'] != expected or run.returncode != int(expected == 'refuted')
            or evidence not in str(target['problems'])
            or any(c is not target and (c['status'] != 'proved' or c['signature'] not in target['dependencies'])
                   for c in checks)):
        raise SystemExit(f'{method}: expected {expected} {evidence}, got {run.stdout}')
    print(f"{method} (nint {target['width']}) {expected}", flush=True)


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
        constants, = snippets('index', 'xml')
        create_project(base, language, 'Counter', constants)
        for code, expected in cases:
            build(base, filename, code)
            verify(base, 'Counter', method, expected, '2147483647' if code == broken else '')


def check_spec(language, fence, filename, method):
    """The tutorial's spec proves with its assumption and breaks Next's Requires without it."""
    code, = snippets('write-a-spec', fence)
    replacements = []
    for patch in snippets('write-a-spec', 'diff'):
        old, new = [''.join(line[1:] for line in patch.splitlines(True) if line.startswith(sign))
                    for sign in '-+']
        if old and new and code.count(old) == 1:
            replacements.append((old, new))
    if len(replacements) != 1:
        raise SystemExit(f'write-a-spec: expected one matching replacement for {language}')
    old, new = replacements[0]
    with TemporaryDirectory() as folder:
        base = Path(folder)
        constants, = snippets('index', 'xml')
        # create_project adds the annotation file for a project named Specs.
        create_project(base, language, 'Specs', constants)
        build(base, filename, code)
        verify(base, 'Specs', method, 'proved', only=True)
        build(base, filename, code.replace(old, new))
        verify(base, 'Specs', method, 'refuted', 'breaks the Requires of', only=True)


def check_guides(language, fence, filename, guides):
    with TemporaryDirectory() as folder:
        base = Path(folder)
        settings, = snippets('index', 'xml', GUIDES)
        create_project(base, language, 'Specs', settings)
        for page, failures in guides.items():
            broken, = snippets(page, fence, GUIDES)
            # Match the patch for this language on bilingual pages.
            replacements = []
            for patch in snippets(page, 'diff', GUIDES):
                old, new = [''.join(line[1:] for line in patch.splitlines(True) if line.startswith(sign))
                            for sign in '-+']
                if old and new and broken.count(old) == 1:
                    replacements.append((old, new))
            if len(replacements) != 1:
                raise SystemExit(f'{page}: expected one matching replacement for {language}')
            old, new = replacements[0]
            commands = '\n'.join(snippets(page, 'sh', GUIDES))
            methods = set(re.findall(r'--only (\w+)', commands))
            if methods != failures.keys():
                raise SystemExit(f'{page}: unexpected --only filters {methods}')
            for code in (broken, broken.replace(old, new)):
                build(base, filename, code)
                for method, reason in failures.items():
                    if code == broken and reason:
                        verify(base, 'Specs', method, 'refuted', reason, only=True)
                    else:
                        verify(base, 'Specs', method, 'proved', only=True)


if __name__ == '__main__':
    subprocess.run(['dotnet', 'build', 'src/DotNetProve', '-c', 'Release', '-v:q'], cwd=ROOT, check=True)
    check('C#', 'csharp', 'Class1.cs', 'Next')
    check('F#', 'fsharp', 'Library.fs', 'next')
    check_spec('C#', 'csharp', 'Class1.cs', 'KeepsOrder')
    check_spec('F#', 'fsharp', 'Library.fs', 'keepsOrder')
    check_guides('C#', 'csharp', 'Class1.cs', {
        'check-substitution': {'SetCount': 'requires more than IStockFeed::SetCount'},
        'check-rounding': {'DiscountRoundsDown': 'returns false'},
        'check-ownership': {'NewDraft': None, 'IsolatedEdit': 'returns false'},
        'check-hashset': {
            'RightPeople': None,
            'KeepEveryApplication': 'returns false',
            'SampleBatch': 'returns false',
        },
        'check-reservations': {'OneConfirmation': 'schedule = ['},
        'prove-a-loop': {'Clear': 'breaks its Ensures'},
        'preserve-duplicates': {'OrderPair': 'breaks Prove.EnsuresPermutation'},
    })
    check_guides('F#', 'fsharp', 'Library.fs', {
        'check-withdrawals': {'dailyLimit': 'returns false'},
        'check-income': {
            'onlyEligible': None,
            'higherLimit': None,
            'exactSelection': 'returns false',
        },
        'check-raise': {
            'noPayCut': None,
            'keepPeople': None,
            'bothPayments': 'returns false',
        },
        'check-beneficiaries': {
            'noHeldPayments': None,
            'moreHolds': None,
            'rightPeople': 'returns false',
        },
        'check-computation-expressions': {'importPolicy': 'fails a Contract.Assert'},
        'check-ownership': {'NewDraft': None, 'IsolatedEdit': 'returns false'},
        'check-managers': {'assignmentPolicy': 'returns false'},
        'check-order-history': {
            'onlyPaidCanShip': None,
            'shipmentRequiresPayment': 'history = [Cancel, Retry, Ship]',
        },
    })
