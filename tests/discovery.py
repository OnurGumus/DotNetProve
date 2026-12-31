"""Exercise discovery separately from verification, including filtered callers."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys

work = Path(sys.argv[1]).resolve()
root = Path(__file__).resolve().parents[1]
out = work / 'discovery'
subprocess.run(['dotnet', 'build', root / 'tests/discovery-fsharp', '-c', 'Release', '-o', out, '-v:q'], check=True)

def run(assembly, *args, expected=0, directory=out, widths="32,64"):
    # Use a generous budget for semantic checks even on loaded CI workers.
    # Separate tests exercise deadlines and stalled solvers.
    if '--suggest' in args and '--suggest-budget' not in args:
        args = (*args, '--suggest-budget', '5000')
    p = subprocess.run(['dotnet', work / 'tool/DotNetProve.dll', directory / (assembly + '.dll'),
                        '--report', 'msbuild', '--widths', widths, *args],
                       env=dict(os.environ, DOTNETPROVE_EDITOR='1'), text=True, capture_output=True, timeout=120)
    assert p.returncode == expected, (p.stdout, p.stderr)
    return p.stdout

for project, fs in [('Discovery', False), ('DiscoveryFs', True)]:
    method = 'divide' if fs else 'Divide'
    assert f'error PROVE003: No spec named {method}' in run(project, '--only', method, expected=1)
    structured = json.loads(run(project, '--suggest', '--report', 'json'))
    guards = {'checkname'} if fs else {'checkname', 'check'}
    assert structured['expectationsMet'] and len(structured['checks']) == len(guards) * 2
    assert {(c['method'].lower(), c['width'], c['status']) for c in structured['checks']} == {
        (guard, width, 'proved') for guard in guards for width in (32, 64)}
    assert structured['discovery']['widths'] == [32, 64] and structured['discovery']['methods']
    if fs:
        invokes = [m for m in structured['discovery']['methods'] if m['name'] == 'Invoke']
        assert len(invokes) == 1 and invokes[0]['method'].startswith('ExamplesFs::Invoke('), invokes
    report = run(project, '--suggest')
    assert report.count('PROVE_EDITOR ') == len(guards) * 2 and 'error PROVE' not in report
    data = [json.loads(s.removeprefix('PROVE_SUGGEST ')) for s in report.splitlines() if s.startswith('PROVE_SUGGEST ')]
    assert all(i['line'] > 0 and i['file'] for i in data)
    def throws(*types):
        if fs:
            return '[<' + '; '.join(f'Throws(typeof<global.System.{t}Exception>)' for t in types) + '>]'
        return '[' + ', '.join(f'Throws(typeof(global::System.{t}Exception))' for t in types) + ']'
    def typed(line):
        return line.startswith(('[Throws(', '[<Throws('))
    exceptions = {i['name'].lower(): [s for s in i['suggestions'] if typed(s)] for i in data}
    assert exceptions['divide'] == [throws('DivideByZero')]
    assert exceptions['divideeither'] == [throws('DivideByZero', 'Overflow')]
    assert exceptions['dividenonzero'] == [throws('Overflow')]
    assert exceptions['catchzero'] == [throws('Overflow')]
    assert not exceptions['catchall']
    assert exceptions['rejectzero'] == [throws('Argument')]
    assert exceptions['checkname'] == [throws('Argument', 'ArgumentNull')]
    assert not exceptions['safedivide']
    assert all(not exceptions[i['name'].lower()] or not any('NoThrow' in s for s in i['suggestions']) for i in data)
    # Check contract proposals independently of the alternative exception list.
    items = {i['name'].lower(): [s for s in i['suggestions'] if not typed(s)] for i in data}
    notes = {i['name'].lower(): i['advice'] for i in data}
    assert len(items['write']) == 1 and 'i >= 0 && i < values.Length' in items['write'][0], (project, items['write'], notes['write'])
    assert 'Result' not in items['write'][0], (project, items['write'], notes['write'])
    assert items['keep'] == (['[<NoEscape>]'] if fs else ['[NoEscape]'])
    assert 'escape' not in items
    marker = '[<NoThrow>]' if fs else '[NoThrow]'
    assert items['identity'][:3] == (['[<Pure>]', '[<NoAlloc>]', marker] if fs else ['[Pure]', '[NoAlloc]', marker])
    assert marker in items['catchall'] and marker not in items['catchzero']
    assert marker in items['safedivide'] and marker in items['denyall']
    assert marker not in items.get('rejectzero', []) and marker not in items['divide']
    assert items['divide'][0] == ('Contract.Requires(n <> 0)' if fs else 'Contract.Requires(n != 0);')
    assert not items.get('length')
    denied = 'not (Contract.Result<bool>())' if fs else '!Contract.Result<bool>()'
    suffix = ')' if fs else ');'
    assert items['canapprove'][-2:] == [f'Contract.Ensures({denied} || {condition}{suffix}'
                                       for condition in ['reviewer', 'not ownRequest' if fs else '!ownRequest']]
    assert 'false' in items['denyall'][-1]
    assert not any(' || ' in s for key in ['denyall', 'either'] for s in items[key])
    legacy = run(project, '--suggest', '--suggest-null-checks')
    enabled = {i['name'].lower(): i for i in (json.loads(s.removeprefix('PROVE_SUGGEST '))
               for s in legacy.splitlines() if s.startswith('PROVE_SUGGEST '))}
    assert enabled['length']['suggestions'][1] == ('Contract.Requires(not (isNull value))' if fs else 'Contract.Requires(value != null);')
    assert items['divide'][1].startswith('Contract.Ensures(')
    guard = items['at' if fs else 'getitem'][0]
    assert ('isNull items' if fs else 'items != null') in guard and 'index >= 0 && index < items.Length' in guard
    def suggested(method):
        return [a['text'] for a in notes.get(method, []) if a['level'] == 'Suggested']
    assert items['before'][-1] == ('Contract.Ensures(Contract.Result<bool>() = (first < last))' if fs
                                   else 'Contract.Ensures(Contract.Result<bool>() == (first < last));')
    # Fallback hints must respect the same source names as proved contracts.
    shadowed = next(m for m in structured['discovery']['methods'] if m['name'].lower() == 'shadowed')
    assert not any(a['level'] == 'Suggested' for a in shadowed['advice']), shadowed
    assert not any(s.startswith('Contract.') for s in shadowed['suggestions']), shadowed
    assert any('items.Count' in clause for clause in suggested('fromlist'))
    assert any(('position' if fs else 'offset') + ' < xs.Count' in clause for clause in suggested('forward'))
    assert not items['forward']
    if not fs:
        for name in ('ViaInterface', 'ViaBase'):
            assert 'Withheld precondition for Dispatch::' + name in report
            assert not items.get(name.lower())
        # A checked native-to-int conversion is safe only on the narrower target.
        assert exceptions['narrow'] == [throws('Overflow')]
        assert exceptions['aliasexit'] == [throws('Argument', 'InvalidOperation')]
        assert not exceptions.get('unsupportedexit')
        assert exceptions['atrequired'] == [throws('IndexOutOfRange')]
        assert exceptions['atoptional'] == [throws('IndexOutOfRange', 'NullReference')]
        assert marker not in items.get('narrow', [])
        assert 'Proved  [NoThrow]' in run(project, '--only', 'Narrow', '--suggest', widths='32')
        assert 'store' not in items and items['allocate'] == ['[Pure]', marker]
        assert not items['unsafedivide'] and not items['badcaller']
        assert exceptions['unsafedivide'] == exceptions['badcaller'] == [throws('DivideByZero')]
        assert notes['unsafedivide'][0]['level'] == 'Refuted' and 'BadCaller' in notes['unsafedivide'][0]['text']
        def hints(method):
            assert not items[method]
            return [a['text'] for a in notes[method] if a['level'] == 'Suggested']
        assert items['checkedsize'] == ['Contract.Requires(start >= 0 && start <= end);',
                                        'Contract.Ensures(Contract.Result<int>() == end - start);']
        assert items['window'] == ['Contract.Requires(start >= 0 && count >= 0 && count <= text.Length - start);',
                                   'Contract.Ensures(Contract.Result<int>() == count);']
        assert items['size'][-1] == 'Contract.Ensures(Contract.Result<int>() == items.Length);'
        assert items['ranked'][-2:] == ['Contract.Ensures(Contract.Result<int>() >= -2);',
                                       'Contract.Ensures(Contract.Result<int>() <= 2);']
        assert hints('clamp') == ['Contract.Requires(low <= high);',
                                  'Contract.Ensures(Contract.Result<int>() >= low && Contract.Result<int>() <= high);']
        assert items['countof'] == ['[Pure]', '[NoAlloc]', marker]
        assert suggested('countof') == ['Contract.Ensures(Contract.Result<int>() == items.Count);']
        assert exceptions['check'] == [throws('ArgumentOutOfRange')]
        assert 'Contract.Requires(min <= max);' not in items['check']
        assert hints('copy') == [f'Contract.Requires(size >= 0 && size <= {a}.Length);' for a in ('src', 'dst')]
        assert hints('drop') == ['Contract.Requires(offset >= 0 && count >= 0 && count <= items.Count - offset);']
        assert hints('reserve') == ['Contract.Requires(capacity >= 0);',
                                    'Contract.Ensures(Contract.Result<int[]>().Length == capacity);']
        assert suggested('bucket') == ['Contract.Ensures(Contract.Result<int>() >= 0);',
                                       'Contract.Ensures(Contract.Result<int>() <= 15);']
        for name in ('guardedindex', 'withoutprefix', 'maybe', 'guardedwrapper'):
            assert not suggested(name), (name, suggested(name))
        assert hints('swap') == ['Contract.Requires(values != null);',
                                 'Contract.Requires(i >= 0 && i < values.Length);',
                                 'Contract.Requires(j >= 0 && j < values.Length);']
        assert 'Contract.Requires(high >= 0 && high < values.Length);' in hints('partition')
        assert not any(a['level'] == 'Suggested' for a in notes.get('sort', []))
        assert any(n['level'] == 'Required for proof' for n in notes['sortrange'])
        assert any(n['level'] == 'Required for proof' for n in notes['shadowedrecursion'])
        assert 'Contract.Requires(other != null);' not in hints('divideandadd')
        assert any('other != null' in a['text'] for a in enabled['divideandadd']['advice'])
        for suffix in ('required', 'optional', 'allowed'):
            nullable = suffix != 'required'
            guard = items['at' + suffix][0]
            assert ('items != null' in guard) == nullable and 'index < items.Length' in guard, guard
            assert guard in enabled['at' + suffix]['suggestions']
            advice = hints('read' + suffix)
            assert 'Contract.Requires(index >= 0 && index < items.Length);' in advice
            assert ('Contract.Requires(items != null);' in advice) == nullable
            assert advice == [a['text'] for a in enabled['read' + suffix]['advice'] if a['level'] == 'Suggested']
        run(project, '--suggest-null-checks', expected=2)
        assert 'Contract.Requires(divisor != 0);' in hints('divideandadd')
        assert any('(long)x + (long)y' in text for text in hints('add'))
        short = run(project, '--suggest', '--suggest-budget', '10', '--only', 'Partition')
        assert 'Incomplete' in short and 'Suggested  Contract.Requires(' in short and '  Proved  ' not in short
        run(project, '--suggest-budget', '50', expected=2)
        run(project, '--suggest', '--suggest-budget', '0', expected=2)
        assert 'unverified caller Examples::BadCaller' in run(project, '--only', 'UnsafeDivide', '--suggest')
        assert 'Checked 1 direct caller' in run(project, '--only', 'Divide', '--suggest')
        run(project, '--only', 'Missing', '--suggest', expected=1)
        run(project, '--suggest', '--replay', expected=2)
    # Compile the exact suggested attribute lists, without the optional guards.
    ext = 'fs' if fs else 'cs'
    fixture = root / 'tests' / ('discovery-fsharp' if fs else 'discovery')
    dest = work / ('throws-' + ext)
    dest.mkdir(exist_ok=True)
    body = ['module RoundTrip' if fs else 'using System; static class RoundTrip {']
    for line in (fixture / ('Examples.' + ext)).read_text().splitlines():
        if any(name + '(' in line.lower().replace(' ', '') for name in ('divideeither', 'dividenonzero', 'checkname', 'rejectzero')):
            name = line.split('(')[0].split()[-1].lower()
            body.extend([exceptions[name][0], line.strip()])
    assert len(body) == 9
    if not fs:
        body.append('}')
    (dest / ('Specs.' + ext)).write_text('\n'.join(body) + '\n')
    proj = 'Specs.' + ext + 'proj'
    template = root / 'tests' / ('inference-fsharp' if fs else 'inference') / proj
    (dest / proj).write_text(template.read_text().replace('../../annotations/', '../'))
    shutil.copy(root / 'annotations' / ('Prove.' + ext), work)
    subprocess.run(['dotnet', 'build', dest, '-c', 'Release', '-o', dest / 'compiled', '-v:q'], check=True)
    checked = json.loads(run('Specs', '--report', 'json', directory=dest / 'compiled'))
    assert len(checked['checks']) == 8 and all(c['status'] == 'proved' for c in checked['checks']), checked
    marked = json.loads(run('Specs', '--suggest', '--report', 'json', directory=dest / 'compiled'))
    assert len(marked['checks']) == 8 and not marked['discovery']['methods'], marked
# Compile the real contract block and make sure a wrapper inherits a
# copy-only guard expressed using its own reordered parameter names.
full = work / 'discovery-contracts'
subprocess.run(['dotnet', 'build', root / 'tests/discovery', '-c', 'Release', '-o', full,
                '-p:DefineConstants=CONTRACTS_FULL', '-v:q'], check=True)
# The same safe body already carries the promise in the contract build.
existing = json.loads(run('Discovery', '--only', 'SafeDivide', '--suggest', '--report', 'json', directory=full))
assert len(existing['checks']) == 2 and all(c['status'] == 'proved' for c in existing['checks'])
assert all('[NoThrow]' not in row['suggestions'] for row in existing['discovery']['methods'])
mapped = run('Discovery', '--only', 'Mapped', '--suggest', directory=full)
blocked = run('Discovery', '--only', 'DivideAmount', '--suggest', directory=full)
assert 'unverified caller Quoter::Quote' in blocked and 'divides by zero' in blocked, blocked
row = next(json.loads(s[14:]) for s in mapped.splitlines() if s.startswith('PROVE_SUGGEST '))
assert not row['suggestions']
assert any(a['level'] == 'Suggested' and a['text'] == 'Contract.Requires(lower >= 3 && upper >= lower);'
           for a in row['advice']), row
print('ok   contract discovery, effects, arena escapes and direct caller checks')
