"""Check each verdict, including rejected annotations and unrealizable histories."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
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
overridden = run(cs, '--opaque', 'Titles::Identity', '--opaque', 'Titles::Strict', code=1)['checks']
choice_override = run(fs, '--only', 'concreteReuse', '--opaque', 'Maps/CommandReuse::label', code=0)['checks']
small = subprocess.run(['dotnet', tool, fs, '--only', 'shortDelay', '--widths', '64'], capture_output=True, text=True,
                       env=os.environ | {'DOTNETPROVE_SMALL_INPUTS': '1'}, timeout=120)
assert small.returncode == 0 and 'delay = 1, retries = 1 ' in small.stdout, small
unsafe_text = subprocess.run(['dotnet', tool, cs, '--only', 'UnsafeTune', '--widths', '32,64'],
                             capture_output=True, text=True, timeout=120)
assert unsafe_text.returncode == 1, unsafe_text
discovery = run(cs, '--suggest', '--suggest-budget', '10000', '--only', 'PerTrack', code=0)['discovery']
track, = discovery['methods']
assert 'ConditionalCaller' in track['withheld'] and 'Titles::Get' in track['withheld'], track
assert not any(s.startswith('Contract.Requires(') for s in track['suggestions']), track
mutations = run(cs, '--mutate', '--only', 'Run', code=0)
assert mutations['expectationsMet'] and not mutations['errors'], mutations

if os.name != 'nt':
    # Count the solver scripts. An undecided obligation must not make the
    # prover read the method again and ask the same questions.
    # A solver not named z3 gets one complete script file per run.
    wrappers = work / 'z3-wrappers'
    wrappers.mkdir()
    env = os.environ | {'REAL_Z3': os.path.abspath(shutil.which(os.environ.get('Z3') or 'z3')), 'Z3_LOG': str(wrappers)}

    def wrap(name, command):
        path = wrappers / name
        path.write_text('#!/bin/sh\n' + command + '\nexec "$REAL_Z3" "$@"\n')
        path.chmod(0o755)
        return path

    def wrapped(wrapper, method):
        return subprocess.run(['dotnet', tool, cs, '--only', method, '--widths', '64', '--report', 'json', '--z3', wrapper],
                              env=env, capture_output=True, text=True, timeout=300)

    counted = wrapped(wrap('counting-solver', 'cp "$1" "$(mktemp "$Z3_LOG/script-XXXXXX")"'), 'Unbounded')
    assert counted.returncode == 1 and 'cannot bound every partial sum' in counted.stdout, counted
    scripts = [path.read_text() for path in wrappers.glob('script-*')]
    assert scripts and all('(check-sat' in script for script in scripts), len(scripts)
    assert len(scripts) == len(set(scripts)), (len(scripts), len(set(scripts)))

    # Replace one answer in the first command's batch and in any retry of
    # that question. Keep the solver's work counter and the safety pass intact.
    # The first ask is the one with a work limit. Reachability goals have
    # a script of their own, apart from the safety checks.
    mixed = wrap('mixed-answers', """if grep -q 'declare-const cmd1 ' "$1" && ! grep -q 'declare-const cmd2 ' "$1" &&
    grep -q "(echo \\"$TARGET\\")" "$1"; then
    "$REAL_Z3" "$@" | awk -v target="$TARGET" '
        /^#/ { skip = ($0 == target); print; if (skip) print "unknown"; next }
        !skip || /^[(]:rlimit / { print }'
    if grep -q '(set-option :rlimit 25000000)' "$1"; then echo "$TARGET" >> "$MARKER"; fi
    exit 0
fi""")

    def unknown_answer(method, target, code):
        marker = wrappers / f'{method}-{target}'
        result = subprocess.run(['dotnet', tool, cs, '--only', method, '--widths', '32,64', '--report', 'json', '--z3', mixed],
                                env=env | {'MARKER': str(marker), 'TARGET': f'#{target}'},
                                capture_output=True, text=True, timeout=120)
        assert result.returncode == code and marker.read_text().splitlines() == [f'#{target}'] * 2, result
        rows = json.loads(result.stdout)['checks']
        assert {row['width'] for row in rows} == {32, 64}, rows
        return rows

    # The final two return paths both reach the goal. Test unknown in either
    # order and check that the second command can still expose an exception.
    for row in unknown_answer('EitherTrack', 3, 0):
        assert row['status'] == 'conditional' and 'history = [Tune]' in row['witness'] and not row['problems'], row
    for row in unknown_answer('FaultAfterSplit', 5, 1):
        assert row['status'] == 'refuted' and 'history = [Tune, ' in row['message'] and len(row['problems']) == 1, row
    # The first obligation in SplitOnce is the throw guard.
    for row in unknown_answer('FaultAfterSplit', 0, 1):
        assert row['status'] == 'unknown' and not row['witness'] and 'throws' in row['message'], row

    # Every question of a workflow search respects a short --timeout.
    limited = wrap('limited-solver', r'{ grep -o ":timeout [0-9]*" "$1" || echo none; } >> "$Z3_LOG/limits"')
    subprocess.run(['dotnet', tool, fs, '--only', 'canReplay', '--widths', '64', '--timeout', '1', '--z3', limited],
                   env=env, capture_output=True, text=True, timeout=120)
    limits = (wrappers / 'limits').read_text().split('\n')[:-1]
    assert limits and all(re.fullmatch(r':timeout \d+', x) and int(x.split()[1]) <= 1000 for x in limits), limits

    # The limit on extending an unconfirmed witness counts Z3's own work, so a
    # slow solver must give the same answers. Here, one command alone takes
    # long enough to have passed a limit of a few seconds.
    slow = wrap('slow-solver', 'sleep 0.4')

    # A solver that reports a high count for the scripts that meet a condition.
    def costly(name, condition):
        return wrap(name, 'out=$("$REAL_Z3" "$@")\ncode=$?\nif ' + condition + """; then
    out=$(printf '%s\\n' "$out" | sed 's/^(:rlimit .*/(:rlimit 20000000)/')
fi
printf '%s\\n' "$out"
exit $code""")

    # One command already uses up the work. The second solver only reports it
    # while a step is read, which must count as well: batches that check
    # obligations label each answer with an echo.
    cost = costly('costly-solver', 'true')
    cost_step = costly('costly-step-solver', '! grep -q "(echo" "$1"')
    with ThreadPoolExecutor() as pool:
        *same, stopped, stopped_step, fault = [json.loads(result.stdout)['checks'][0] for result in pool.map(wrapped,
            (slow, slow, cost, cost_step, cost),
            ('GuaranteedAfterCandidate', 'GuaranteedAfterScan', 'GuaranteedAfterCandidate', 'GuaranteedAfterScan', 'FaultAfterCandidate'))]
    for row in same:
        assert row['status'] == 'conditional' and row['expectationMet'], row
    for row in (stopped, stopped_step):
        assert row['status'] == 'skipped' and '[OpaqueDeterministic]' in row['message'], row
    # The safety pass has no such limit and still finds the second command.
    assert fault['status'] == 'refuted' and re.search(
        r'history = \[(Tune|Stop), (Tune|Stop)\]', fault['message']), fault
    # Only a batch that can be cached costs anything. Reusing its answers must
    # not let the next run search further. The counted scripts show how far.
    cost_cached = costly('costly-cached-solver', """grep -q '(get-info :rlimit)' "$1" && echo >> "$Z3_LOG/counted" &&
    grep -q '(echo' "$1" && ! printf '%s\\n' "$out" | grep -qx sat""")
    env['DOTNETPROVE_CACHE_FILE'] = str(work / 'witness-cache')
    tally = wrappers / 'counted'
    lengths = []
    for _ in range(2):
        tally.unlink(missing_ok=True)
        row, = json.loads(wrapped(cost_cached, 'FirstTrack').stdout)['checks']
        assert row['status'] == 'skipped' and '[OpaqueDeterministic]' in row['message'], row
        lengths.append(len(tally.read_text()))
    assert lengths[0] == lengths[1] > 0, lengths

    # Keep the goal work fixed and vary only the cost of shrinking.
    # Three unanswered questions per round trip the unanswered limit on
    # round three. An expensive first round consumes the work budget alone.
    shrinking = wrap('unanswered-shrinking', """work=1000
if grep -q '(set-option :rlimit 10000000)' "$1"; then
    echo >> "$Z3_LOG/shrinking-$SHRINK_WORK"
    work=$SHRINK_WORK
fi
"$REAL_Z3" "$@" | awk -v work="$work" -v shrinking="$SHRINK_WORK" '
    /^[(]:rlimit / { print "(:rlimit " work ")"; next }
    /^#/ && work == shrinking { print; print ($0 == "#0" ? "unsat" : "unknown"); skip = 1; next }
    !skip { print }'
exit 0""")
    witnesses = []
    for work_count, rounds in [('100', 3), ('10000000', 1)]:
        retried = subprocess.run(['dotnet', tool, fs, '--only', 'canRetry', '--widths', '64', '--report', 'json', '--z3', shrinking],
                                 env=env | {'SHRINK_WORK': work_count, 'DOTNETPROVE_CACHE_FILE': str(work / f'shrink-{work_count}')},
                                 capture_output=True, text=True, timeout=120, check=True)
        row, = json.loads(retried.stdout)['checks']
        assert row['status'] == 'conditional' and 'DropFail' in row['witness'], row
        assert len((wrappers / f'shrinking-{work_count}').read_text().splitlines()) == rounds, retried
        witnesses.append(row['witness'])
    assert witnesses[0] == witnesses[1], witnesses

for method in ('Direct', 'Expected'):
    inferred = run(cs, '--infer', '--only', method, code=0)['checks']
    rows = [row for row in inferred if row['method'] == method]
    assert {row['width'] for row in rows} == {32, 64}
    assert all(row['status'] == 'conditional' and not row['suggestions'] for row in rows), rows
for method in ('Same', 'Relayed'):
    clauses = run(cs, '--mutate-contracts', '--only', method, code=1)['contracts']
    assert {row['width'] for row in clauses} == {32, 64}
    for row in clauses:
        assert row['opaqueAssumptions'] == ['Titles::Get(String)String'], row
        if method == 'Same':
            # One caller already fails with the original guarantee.
            assert row['status'] == 'inconclusive', row
            assert {c['caller'].split('(')[0]: c['status'] for c in row['callers']} == {
                'Titles::Expected': 'required', 'Titles::Relayed': 'required', 'Titles::Unexpected': 'inconclusive'
            }, row
        else:
            assert row['status'] == 'uncovered' and not row['callers'], row

selected = run(cs, '--mutate', '--only', 'Channels::Set(Channels/Band,Channels/Switch)Channels/Band', code=0)
assert selected['counts'] == {'killed': 4} and not selected['errors'], selected
ambiguous = run(cs, '--mutate', '--only', 'Channels::Set(Channels/Power,Channels/Switch)Channels/Power', code=1)
assert any('ambiguous' in e for e in ambiguous['errors']), ambiguous

for width in (32, 64):
    def expect(name, status, *details):
        row, = (c for c in checks if c['width'] == width and c['method'] == name)
        assert row['status'] == status and all(s in row['message'] for s in details), row
        conditional_witnesses = ('SameStation', 'AnyTrack', 'EitherTrack', 'selected', 'opaqueReuse', 'opaqueDistinct',
                                 'GuaranteedAfterSeed', 'GuaranteedAfterCandidate', 'GuaranteedAfterScan',
                                 'GuaranteedPick', 'GuaranteedDial', 'SecondDial', 'NamedOnReachable', 'canFail', 'canReplay', 'canRetry')
        assert bool(row.get('witness')) == (status == 'reachable' or name in conditional_witnesses), row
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
    expect('Identity', 'proved')
    expect('RepeatIdentity', 'proved')
    helper, = (c for c in overridden if c['width'] == width and c['method'] == 'Identity')
    caller, = (c for c in overridden if c['width'] == width and c['method'] == 'RepeatIdentity')
    assert helper['status'] == 'proved' and not helper.get('opaqueAssumptions'), helper
    assert caller['status'] == 'conditional' and caller['opaqueAssumptions'] == ['Titles::Identity(String)String'], caller
    # Methods that cannot report the assumption keep their own verdicts.
    for method in ('QuietIdentity', 'IdentityLength', 'UsesIdentityLength'):
        expect(method, 'proved')
        kept, = (c for c in overridden if c['width'] == width and c['method'] == method)
        assert kept['status'] == 'proved' and not kept.get('opaqueAssumptions'), kept
    for method, details in (('StrictThrows', 'throws'), ('ShortIdentity', 'breaks its Ensures'), ('OneIdentity', 'returns false')):
        expect(method, 'refuted', details)
        kept, = (c for c in overridden if c['width'] == width and c['method'] == method)
        assumed = ['Titles::Identity(String)String'] if method == 'OneIdentity' else []
        assert kept['status'] == 'refuted' and kept['expectationMet'] and (kept.get('opaqueAssumptions') or []) == assumed, kept
    for method in ('NamedOnMachine', 'NamedOnReachable'):
        row = expect(method, 'conditional', 'WitnessChecks::Code')
        assert row['expectationMet'] and row['opaqueAssumptions'] == ['WitnessChecks::Code(String)String'], row
    expect('NamedElsewhere', 'skipped', 'belongs on a [Prove], [ProveFails], [StateMachine] or [Reachable] spec')
    expect('Unbounded', 'skipped', 'cannot bound every partial sum')
    for method in ('OffsetCapacity', 'StampCapacity'):
        if width == 32:
            expect(method, 'refuted', 'too large for the target address space')
        else:
            expect(method, 'proved')
    for method in ('SmallerCapacity', 'DateCapacity', 'BroadcastCapacity', 'LocalRange', 'OffsetRange'):
        expect(method, 'proved')

    expect('ImpossibleMiss', 'skipped', 'approximate IndexOf')
    expect('ImpossibleMatch', 'skipped', 'approximate SequenceEqual')
    expect('ConcreteRows', 'error', "unreachable decision rule 'different'")
    expect('OpaqueRows', 'skipped', '[DecisionTable]', '[OpaqueDeterministic]', 'StationTable::Label')
    expect('OpaqueTarget', 'skipped', '[Reachable]', '[OpaqueDeterministic]')
    expect('UnsafeOpaqueSeed', 'refuted', 'throws', 'history = [Stop]', 'prior state = Off')
    dependent = expect('DependsOnName', 'skipped', '[Reachable]', '[OpaqueDeterministic]')
    assert not dependent['expectationMet'] and not dependent['problems'], dependent
    for method, depth in [('GuaranteedAfterSeed', 1), ('GuaranteedAfterCandidate', 2)]:
        later_goal = expect(method, 'conditional', 'WitnessChecks::Name')
        assert later_goal['expectationMet'] and re.search(
            r'history = \[(Tune|Stop)' + r', (Tune|Stop)' * (depth - 1) + r'\]', later_goal['witness']), later_goal
    expect('GuaranteedAfterScan', 'conditional', 'WitnessChecks::Name')
    expect('OnlyOneTrack', 'skipped', '[Reachable]', '[OpaqueDeterministic]')
    expect('FirstTrack', 'skipped', '[Reachable]', '[OpaqueDeterministic]')
    for method, command in [('GuaranteedPick', 'Pick'), ('GuaranteedDial', 'Dial(1)'), ('SecondDial', 'Dial(2)')]:
        row = expect(method, 'conditional', 'WitnessChecks::Name')
        assert row['expectationMet'] and f'history = [{command}]' in row['witness'], row
    expect('UncertainDial', 'skipped', '[Reachable]', '[OpaqueDeterministic]')
    expect('FaultAfterSplit', 'refuted', 'throws', 'history = [Tune, ')
    dial_fault = expect('UnsafeDial', 'refuted', 'throws', 'prior state = Power(true)')
    assert re.search(r'history = \[Dial\(-?\d+\), Dial\(-?\d+\)\]', dial_fault['message']), dial_fault
    confirmed = expect('UnsafeConfirmedTune', 'refuted', 'throws', 'history = [Stop]')
    assert 'reachability goal holds' not in confirmed['message'], confirmed
    problem, = confirmed['problems']
    assert problem['answer'] == 'sat' and 'throws' in problem['message'], problem
    later = expect('FaultAfterCandidate', 'refuted', 'throws', 'prior state = Player(', 'WitnessChecks::Name')
    assert re.search(r'history = \[(Tune|Stop), (Tune|Stop)\]', later['message']), later
    assert len(later['problems']) == 1 and later['problems'][0]['answer'] == 'sat', later
    unsafe = expect('UnsafeTune', 'refuted', 'throws', 'history = [Stop]')
    assert len(unsafe['problems']) == 1 and unsafe['problems'][0]['answer'] == 'sat', unsafe
    assert any(f'UnsafeTune (nint {width})' in line and 'throws' in line and 'history = [Stop]' in line
               for line in unsafe_text.stdout.splitlines()), unsafe_text.stdout
    for method in ('SameStation', 'AnyTrack', 'EitherTrack'):
        row = expect(method, 'conditional', 'history = [Tune]', 'example state = ', 'WitnessChecks::Name')
        assert row['expectationMet'] and row['opaqueAssumptions'] == ['WitnessChecks::Name(String)String'], row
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
    expect('selected', 'conditional', 'history = [Cue("FM", 0, ', '::label(String)String')
    expect('dependentCue', 'skipped', '[Reachable]', '[OpaqueDeterministic]')
    pair = 'history = [Choice1Of2(7), Choice1Of2(7)]'
    reuse = 'command 2 reuses command 1'
    expect('concreteReuse', 'reachable', pair, reuse)
    replay, = (r for r in choice_override if r['width'] == width and r['method'] == 'concreteReuse')
    assert replay['status'] == 'conditional' and replay['expectationMet'], replay
    assert replay['opaqueAssumptions'] == ['Maps/CommandReuse::label(String)String'], replay
    assert pair in replay['witness'] and reuse in replay['witness'], replay
    for method in ('opaqueReuse', 'opaqueDistinct'):
        row = expect(method, 'conditional', pair, '::label(String)String')
        assert (reuse in row['witness']) == (method == 'opaqueReuse'), row
    locked = expect('lockedTracks', 'refuted', 'transition rule fails', '), Lock, Cue(')
    tracks = re.findall(r'Cue\((-?\d+)\)', locked['message'].splitlines()[0])
    assert len(tracks) == 2 and tracks[0] != tracks[1], locked

    # A transition that calls real admission code used to repeat hundreds of
    # slow questions per command and not return for many minutes.
    for method in ('secondNeedsFirst', 'queuedHasTime', 'failureStays'):
        expect(method, 'conditional', 'all finite histories', 'Outbox::hash')
    text, time = r'(?:null|"[^"]*")', r'[0-8]'
    submit = rf'Submit\({text}, {text}, {time}\)'
    for method, history in (('canFail', rf'{submit}, DropFail'),
                            ('canReplay', rf'Submit\(({text}, {text}), {time}\), Submit\(\1, {time}\)'),
                            ('canRetry', rf'{submit}, (?:{submit}, DropFail|DropFail, {submit}), DropOk')):
        row = expect(method, 'conditional', 'Outbox::hash')
        assert row['expectationMet'] and re.search(rf'history = \[{history}\]', row['witness']), row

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
