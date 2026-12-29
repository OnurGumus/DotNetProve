"""Check that all 75 lessons reject specific faults.

Run check.py on the originals first. Each substitution touches Solution only.
Share the lesson edits and runtime examples with dotnet prove example.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from check import build, check_solution_text, here, root, tool

lessons = json.loads((here / 'lessons.json').read_text())
faults = []
witnesses = {}
for name, lesson in lessons.items():
    cs = lesson['csharp']
    fs = lesson.get('fsharp', cs)
    methods = tuple(lesson.get('refute', []))
    if bool(methods) == ('witness' in lesson) or not set(methods) <= set(lesson['proofs']):
        raise SystemExit(f'{name} needs either named refutations or a runtime witness')
    faults.append((name, methods, cs['before'], cs['after'], fs['before'], fs['after']))
    if 'witness' in lesson:
        w = lesson['witness']
        witnesses[name] = (w['call'], w['original'], w['changed'], w.get('setup', 'var s = new Solution();'))


# These edits exercise the surrounding traversal independently of the helper
# faults above. A changed driver may no longer admit the induction rule.
# Keep such diagnostics separate from actual counterexamples.
traversal_faults = [
    ('LetterCombinations', 'EverySpelling', 'int i = 0;', 'int i = 1;',
     'let mutable i = 0', 'let mutable i = 1'),
    ('CombinationSum', 'EverySubset', 'result, 1, k, n', 'result, 2, k, n'),
    ('DecodeString', 'EveryEncoding', 'frames.Push(state)', 'frames.Push(empty)'),
    ('EvaluateDivision', 'AllRatios', 'weight.Item2, weight.Item1', 'weight.Item1, weight.Item2',
     'edge[1], edge[0], den, num', 'edge[1], edge[0], num, den'),
]
unsupported = {
    'EveryEncoding': 'expected a balanced frame fold',
    'AllRatios': 'could not establish weighted graph invariant at directed product',
}


# Each edit must both break a concrete public result and prevent AllRatios
# from accepting the changed arithmetic. The rounding helper is unchanged.
scale_call = 'System.Math::ScaleB(Double,Int32)Double'
ratio_faults = [
    ('Lost significand bit', scale_call, '52 - Math.ILogB', '51 - Math.ILogB'),
    ('Incorrect exponent alignment', 'binade comparison',
     'Math.Max(0, -exponent)', 'Math.Max(0, 1 - exponent)', 'max 0 (-e)', 'max 0 (1 - e)'),
    ('Incorrect final scale', scale_call,
     '(double)significand, unit)', '(double)significand, unit + 1)',
     'else significand), unitExponent)', 'else significand), unitExponent + 1)'),
]


def prepare(work, edits, *, changed=True):
    folder = work / 'examples/algorithms'
    folder.mkdir(parents=True)
    (work / 'annotations').mkdir()
    for ext in ('cs', 'fs'):
        shutil.copy(root / f'annotations/Prove.{ext}', work / 'annotations')
    for file in ('Directory.Build.props', 'NuGet.Config'):
        shutil.copy(here / file, folder)
    (folder / 'FSharp').mkdir()
    shutil.copy(here / 'FSharp/LeetCode.fsproj', folder / 'FSharp')
    for name, _, old, new, *fs in edits:
        project = folder / name
        project.mkdir()
        shutil.copy(here / name / f'{name}.csproj', project)
        for ext, (before, after) in [('cs', (old, new)), ('fs', fs or (old, new))]:
            shutil.copy(here / name / f'Proof.{ext}', project)
            path = here / name / ('Trie.cs' if name == 'Trie' and ext == 'cs' else f'Solution.{ext}')
            text = path.read_text()
            check_solution_text(path, text)
            if text.count(before) != 1:
                raise SystemExit(f'Expected one occurrence of {before!r} in {path}')
            if changed:
                text = text.replace(before, after)
                check_solution_text(path, text)
            (project / path.name).write_text(text)
    return folder



def check_witnesses(work, edits):
    # Build each version once. Namespace the independent C# solutions so they
    # can share a runner, just as the F# solutions share LeetCode.fsproj.
    for changed in (False, True):
        folder = prepare(work / ('changed' if changed else 'original'), edits, changed=changed)
        runner = folder / 'Witnesses'
        runner.mkdir()
        (runner / 'Witnesses.csproj').write_text(
            '<Project Sdk="Microsoft.NET.Sdk"><ItemGroup>'
            '<ProjectReference Include="../FSharp/LeetCode.fsproj" />'
            '</ItemGroup></Project>')
        calls = []
        for name, *_ in edits:
            source = (folder / name / 'Solution.cs').read_text()
            (runner / f'{name}.cs').write_text(f'namespace Examples.{name};\n{source}')
            expr, original, faulty, *setup = witnesses[name]
            expected = faulty if changed else original
            for language, ns in [('C#', 'Examples'), ('F#', 'LeetCode')]:
                initial = setup[0] if setup else 'var s = new Solution();'
                initial = initial.replace('new ', f'new {ns}.{name}.')
                label = f'{language} {name} {"edited" if changed else "original"}'
                calls.append(f'''{{
    {initial}
    var actual = {expr};
    var edited = {str(changed).lower()};
    if (edited && actual == {original})
    {{
        Console.Error.WriteLine("{label} left the answer unchanged");
        return 1;
    }}
    if (actual != {expected})
    {{
        Console.Error.WriteLine($"{label} expected '{{{expected}}}', got '{{actual}}'");
        return 1;
    }}
    Console.WriteLine($"{label} returned '{{actual}}' at runtime");
}}''')
        (runner / 'Program.cs').write_text('\n'.join(calls + ['return 0;']))
        build(runner, 'Release')
        subprocess.run(['dotnet', runner / 'bin/Release/net10.0/Witnesses.dll'], check=True, timeout=60)


def check_edit(assembly, method, reason=None):
    result = subprocess.run(['dotnet', tool, assembly, '--only', method, '--widths', '32,64',
                             '--z3', os.getenv('Z3', 'z3'), '--report', 'json'],
                            stdout=subprocess.PIPE, text=True)
    report = json.loads(result.stdout)
    checks = report['checks']
    status = 'skipped' if reason else 'refuted'
    if (result.returncode != 1 or report.get('error') or sorted(c['width'] for c in checks) != [32, 64] or
            any(c['method'] != method or c['status'] != status or c['diagnostics'] or
                (reason and reason not in c['message']) or
                c['expectedFailure'] for c in checks)):
        raise SystemExit(f'{assembly.stem} expected {status} for {method}\n{result.stdout}')
    verdict = 'rejected the unsupported implementation for' if reason else 'refuted'
    print(f'{assembly.stem} {verdict} {method} at 32 and 64 bits', flush=True)


def check_ratios(work):
    name = 'EvaluateDivision'
    for index, (witness, reason, *edit) in enumerate(ratio_faults):
        folder = prepare(work / str(index), [(name, 'AllRatios', *edit)])
        shutil.copy(here / name / 'Program.cs', folder / name)
        runtime = folder / 'FSharp/Runtime'
        runtime.mkdir()
        shutil.copy(here / 'FSharp/Runtime/Runtime.csproj', runtime)
        for project, assembly, runner, executable in [
            (folder / name, name, folder / name, name),
            (folder / 'FSharp', 'LeetCode', runtime, name + 'Tests'),
        ]:
            build(runner, 'Release', f'-p:Example={name}')
            result = subprocess.run(['dotnet', runner / f'bin/Release/net10.0/{executable}.dll'],
                                    capture_output=True, text=True)
            if result.returncode != 1 or result.stderr.strip() != witness:
                raise SystemExit(f'{assembly} expected {witness}\n{result.stdout}{result.stderr}')
            print(f'{assembly} reproduced "{witness}"', flush=True)
            build(project, 'Proof')
            check_edit(project / f'bin/Proof/net10.0/{assembly}.dll', 'AllRatios',
                       'could not establish weighted graph invariant at ' + reason)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only', metavar='PROJECT', help='Run the deliberate edit for one project in both languages')
    parser.add_argument('--traversals', action='store_true',
                        help='Test enumeration, frame, graph and binary64 arithmetic faults separately')
    args = parser.parse_args()
    projects = {p.parent.name for p in here.glob('*/Proof.fs')}
    if sorted(edit[0] for edit in faults) != sorted(projects) or not witnesses.keys() <= projects:
        raise SystemExit('Expected one exercise per paired project')
    edits = traversal_faults if args.traversals else faults
    if args.only:
        if args.traversals:
            parser.error('Use --only for a single lesson or --traversals for the additional checks')
        edits = [edit for edit in edits if edit[0] == args.only]
        if not edits:
            parser.error(f'Unknown lesson {args.only}')
        name, _, old, new, *fs = edits[0]
        for language, (before, after) in [('C#', (old, new)), ('F#', fs or (old, new))]:
            print(f'{name} ({language})\n- {before}\n+ {after}', flush=True)
    with tempfile.TemporaryDirectory(prefix='prove-steps-') as tmp:
        work = Path(tmp).resolve()
        if not args.traversals:
            cases = [e for e in edits if e[0] in witnesses]
            if cases:
                check_witnesses(work, cases)
            edits = [e for e in edits if e[0] not in witnesses]
            if not edits:
                raise SystemExit(0)
        build(root / 'src/DotNetProve', 'Release')
        folder = prepare(work, edits)
        build(folder / 'FSharp', 'Proof')
        for name, methods, *_ in edits:
            build(folder / name, 'Proof')
            for method in (methods,) if isinstance(methods, str) else methods:
                reason = unsupported.get(method) if args.traversals else None
                check_edit(folder / name / f'bin/Proof/net10.0/{name}.dll', method, reason)
                check_edit(folder / 'FSharp/bin/Proof/net10.0/LeetCode.dll', method, reason)
        if args.traversals:
            # A symlinked temp path can hide the F# project reference during restore.
            check_ratios(work / 'ratios')
