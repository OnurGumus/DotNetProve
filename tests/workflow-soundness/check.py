"""Check each verdict, including rejected annotations and unrealizable histories."""
import json
from pathlib import Path
import re
import subprocess
import sys

work = Path(sys.argv[1]).resolve()
fixtures = Path(__file__).resolve().parent
tool = work / 'tool' / 'DotNetProve.dll'


def build(language, name):
    out = work / 'workflow-soundness' / language
    subprocess.run(['dotnet', 'build', fixtures / language, '-c', 'Release', '-o', out, '-v:q'],
                   check=True, timeout=120)
    return out / (name + '.dll')


def run(dll, *options, code):
    result = subprocess.run(['dotnet', tool, dll, '--widths', '32,64', '--report', 'json', *options],
                            capture_output=True, text=True, timeout=120)
    assert result.returncode == code, (result.returncode, result.stdout, result.stderr)
    return json.loads(result.stdout)


cs = build('csharp', 'Rules')
fs = build('fsharp', 'Maps')
checks = run(cs, code=1)['checks'] + run(fs, code=1)['checks']
discovery = run(cs, '--suggest', '--only', 'PerTrack', code=0)['discovery']
track, = discovery['methods']
assert 'ConditionalCaller' in track['withheld'] and 'Titles::Get' in track['withheld'], track
assert not any(s.startswith('Contract.Requires(') for s in track['suggestions']), track
mutations = run(cs, '--mutate', '--only', 'Run', code=0)
assert mutations['expectationsMet'] and not mutations['errors'], mutations

for method in ('Direct', 'Expected'):
    inferred = run(cs, '--infer', '--only', method, code=0)['checks']
    rows = [row for row in inferred if row['method'] == method]
    assert {row['width'] for row in rows} == {32, 64}
    assert all(row['status'] == 'conditional' and not row['suggestions'] for row in rows), rows
for method in ('Same', 'Relayed'):
    clauses = run(cs, '--mutate-contracts', '--only', method, code=1)['contracts']
    assert {row['width'] for row in clauses} == {32, 64}
    assert all(row['status'] == 'inconclusive' and 'Titles::Get' in row['message'] for row in clauses), clauses

selected = run(cs, '--mutate', '--only', 'Channels::Set(Channels/Band,Channels/Switch)Channels/Band', code=0)
assert selected['counts'] == {'killed': 4} and not selected['errors'], selected
ambiguous = run(cs, '--mutate', '--only', 'Channels::Set(Channels/Power,Channels/Switch)Channels/Power', code=1)
assert any('ambiguous' in e for e in ambiguous['errors']), ambiguous

for width in (32, 64):
    def expect(name, status, *details):
        row, = (c for c in checks if c['width'] == width and c['method'] == name)
        assert row['status'] == status and all(s in row['message'] for s in details), row
        assert bool(row.get('witness')) == (status == 'reachable'), row
        return row

    for method in ('LiveCopy', 'LiveBacking'):
        if width == 32:
            expect(method, 'refuted', 'keeps arrays live beyond the target address space')
        else:
            expect(method, 'proved')
    expect('BackingFits', 'proved')
    expect('inconsistentFilter', 'skipped', '[Reachable]', 'approximate List.filter')
    # The exact filter still exposes a null list in the command payload.
    expect('uniformFilter', 'refuted', 'enumerates a null collection', 'history = [Load(Batch(null)')
    for method in ('LateGoalFault', 'LateDataFault'):
        expect(method, 'refuted', 'throws', 'history = [Go, Go]')
    for method in ('Reject', 'CannotReturn'):
        expect(method, 'skipped', '[OpaqueDeterministic]', '[MustThrow]')
    expect('ConditionalCaller', 'conditional', 'Titles::Get')
    for method in ('OffsetCapacity', 'StampCapacity'):
        if width == 32:
            expect(method, 'refuted', 'too large for the target address space')
        else:
            expect(method, 'proved')
    for method in ('SmallerCapacity', 'DateCapacity', 'BroadcastCapacity', 'LocalRange', 'OffsetRange'):
        expect(method, 'proved')

    expect('ImpossibleMiss', 'skipped', 'approximate IndexOf')
    expect('ImpossibleMatch', 'skipped', 'approximate SequenceEqual')
    expect('OpaqueTarget', 'skipped', '[Reachable]', '[OpaqueDeterministic]')
    for method in ('UnsafeStart', 'UnsafeDataStart'):
        expect(method, 'refuted', 'throws', 'history = [Stop]')
    incomplete = expect('Incomplete', 'skipped', 'no counterexample through', 'WitnessChecks::Name')
    assert incomplete['opaqueAssumptions'] == ['WitnessChecks::Name(String)String'], incomplete
    expect('Ambiguous', 'skipped', 'ambiguous')
    for method in ('RawDate', 'RawOffset', 'RawInput'):
        expect(method, 'skipped', 'physical layout')
    for method in ('ValidDate', 'ValidList', 'validDate', 'count', 'replacement', 'Closes', 'Opens'):
        expect(method, 'proved')
    expect('signedDuration', 'refuted', 'returns false')
    expect('NegativeDate', 'unreachable')
    expect('EarliestDate', 'reachable', 'ValidBroadcast(true)')
    expect('impossible', 'unreachable')
    expect('possible', 'reachable', 'Inspect(')
    expect('stagedGoal', 'reachable', 'history = [Ignore, Ignore]')
    locked = expect('lockedTracks', 'refuted', 'transition rule fails', '), Lock, Cue(')
    tracks = re.findall(r'Cue\((-?\d+)\)', locked['message'].splitlines()[0])
    assert len(tracks) == 2 and tracks[0] != tracks[1], locked

    for marker in ('Throws', 'MustThrow'):
        expect('With' + marker, 'skipped', '[Reachable]', '[' + marker + ']')
    expect('SelfInvariant', 'refuted', "[Invariant] 'SelfInvariant' fails", 'history = []')

    expect('EarlyGoal', 'refuted', "[Invariant] 'Safe' fails", 'history = [Go, Go]', 'state = Bad')
    expect('InitialGoal', 'refuted', "[Invariant] 'WithinOne' fails", 'history = [Go, Go]', 'state = Queue(2)')
    for method in ('CheckedGoal', 'CheckedDataGoal'):
        assert 'history = [Go]' in expect(method, 'reachable')['witness']

    for method in ('Same', 'Expected', 'Unexpected'):
        row = expect(method, 'refuted' if method == 'Unexpected' else 'conditional', 'conditional on', 'Titles::Get')
        assert row['opaqueAssumptions'] == ['Titles::Get(String)String'], row

    # One interpretation must justify all calls in the history. A bounded
    # search that cannot find one leaves the property open.
    inconsistent = expect('Consistency', 'skipped', 'no counterexample through', 'Workflow::Get')
    assert not inconsistent['problems'], inconsistent
    expect('RealFailure', 'refuted', 'history = [Go, Go]', 'Workflow::Get')

    rows = [m for m in mutations['mutations'] if m['width'] == width]
    assert len(rows) == 4, rows
    for command, rule in [('Request', 'Closes'), ('Action', 'Opens')]:
        edits = [m for m in rows if 'Overloads/' + command + ')' in m['method']]
        assert len(edits) == 2, rows
        for edit in edits:
            assert edit['status'] == 'killed' and not edit['unresolved'], edit
            assert edit['specs'] == edit['killedBy'] and len(edit['specs']) == 1, edit
            assert edit['specs'][0].startswith('Overloads::' + rule + '('), edit

print('ok   workflow time, map cardinality, opaque histories, reachability and overloaded mutations at both widths')
