"""Mine unannotated transitions, compile the proposed specs and prove them independently."""
from pathlib import Path
import json
import os
import subprocess
import sys

work = Path(sys.argv[1]).resolve()
root = Path(__file__).resolve().parents[1]
tool = work / 'tool/DotNetProve.dll'

def run(dll, *args, code=0):
    proc = subprocess.run(['dotnet', tool, dll, '--widths', '32,64', '--report', 'msbuild', *args],
                          env=dict(os.environ, DOTNETPROVE_EDITOR='1'), text=True, capture_output=True, timeout=60)
    assert proc.returncode == code, (proc.stdout, proc.stderr)
    return proc.stdout

def discover(dll, method, *args):
    budget = '15000' if 'histories-identities' in str(dll) else '5000'
    output = run(dll, '--only', method, '--suggest', '--suggest-specs', '--suggest-budget', budget, *args)
    row, = [json.loads(line.removeprefix('PROVE_SUGGEST ')) for line in output.splitlines()
            if line.startswith('PROVE_SUGGEST ')]
    assert row['name'] == method
    assert all('StateMachine' not in s for s in row['suggestions'])
    facts = {a['text']: a.get('spec') for a in row['advice'] if a['level'] == 'Invariant'}
    assert all(spec and spec in output for spec in facts.values()), output
    return facts, output

for project, ext, name in [('histories', 'cs', 'Apply'), ('histories-fsharp', 'fs', 'apply'),
                           ('histories-unions', 'fs', 'apply'), ('histories-payload', 'fs', 'apply'),
                           ('histories-records', 'fs', 'apply'), ('histories-identities', 'fs', 'apply')]:
    fixture = root / 'tests' / project
    dest = work / (project + '-mined')
    dest.mkdir(exist_ok=True)
    src = dest / ('Orders.' + ext)
    proj = 'Specs.' + ext + 'proj'
    (dest / proj).write_text((fixture / proj).read_text().replace('../../annotations/', str(root / 'annotations') + '/'))
    start = (fixture / src.name).read_text().split('[StateMachine' if ext == 'cs' else '[<StateMachine')[0].rstrip()
    end = '\n}\n' if ext == 'cs' else '\n'
    extra = '''
    static Status Alternate(Status s, Command c) =>
        s == Status.Pending && (int)c == 42 ? Status.Paid : Apply(s, c);
    static Status Twice(Status s, Command c) =>
        s == Status.Paid && c == Command.Pay ? Status.Shipped : Apply(s, c);
    static Status Wide(Status s, Command c) =>
        (System.IntPtr.Size == 8 || System.UIntPtr.Size == 8) && s == Status.Pending && c == Command.Retry
            ? Status.Shipped : Apply(s, c);
    enum Lamp { @default, @new }
    enum Switch { @switch, Down }
    static Lamp @event(Lamp s, Switch c) => c == Switch.@switch ? Lamp.@new : s;
    static Lamp cmd(Lamp s, Switch c) => @event(s, c);
''' if ext == 'cs' else '''
type Lamp = ``default`` = 0 | ``new`` = 1
type Switch = Up = 0 | Down = 1
let ``mod`` (s: Lamp) c = if c = Switch.Up then Lamp.``new`` else s
let after s c = ``mod`` s c
''' if project == 'histories-fsharp' else ""
    def build(snippets):
        src.write_text(start + '\n' + extra + '\n'.join(snippets) + end)
        subprocess.run(['dotnet', 'build', dest, '-c', 'Release', '-o', dest / 'out', '-v:q'], check=True)
        return dest / 'out/Specs.dll'
    dll = build([])
    facts, output = discover(dll, name)
    if project == 'histories-identities':
        assert 'When Status = Approved, Requester <> Approver.' in facts, output
        assert 'Reaching Status = Approved requires Submit.' in facts
        assert 'Reaching Status = Approved requires Approve.' in facts
        assert 'Reaching Status = Approved requires Reject.' not in facts
    elif project == 'histories-records':
        assert 'From initial ({ Status = Draft' in output
        separation = 'When Status = Approved, Requester <> Approver.'
        assert separation in facts and 'nameof initial' in facts[separation]
        assert 'When Status = Approved, Signed = true.' in facts
        assert 'Reaching Status = Approved requires Submit.' in facts
        assert 'Reaching Status = Approved requires Approve.' in facts
        assert 'Reaching Status = Approved requires Approve(Alice).' not in facts
        fixture_dll = work / project / 'Specs.dll'
        broken, output = discover(fixture_dll, 'broken')
        assert separation not in broken
        assert 'Status = Approved with Requester = Approver via [Submit(Alice), Approve(Alice)]' in output
        pending, output = discover(fixture_dll, name, '--suggest-initial', 'pendingBob')
        assert 'From pendingBob ({ Status = Pending, Requester = Bob' in output
        assert 'Reaching Status = Approved requires Submit.' not in pending
        for method, initial in [('apply', 'missing'), ('apply', 'unknown'), ('invalid', 'initial'),
                                ('change', 'mutableStart'), ('rename', 'named')]:
            none, output = discover(fixture_dll, method, '--suggest-initial', initial)
            assert not none and 'Incomplete' in output, output
    elif project == 'histories-payload':
        assert 'From Draft (first union case, confirm the start)' in output
        assert 'Reaching Approved requires Approve.' in facts
        assert 'Reaching Approved requires Approve(Manager).' in facts
        assert 'Reaching Approved requires Approve(Clerk).' not in facts
        assert 'Reaching Approved requires Submit(Invoice).' in facts
        assert 'Approve(Manager) is idempotent on reachable states.' in facts
        assert 'Approve is idempotent on reachable states.' not in facts
        fixture_dll = work / project / 'Specs.dll'
        broken, output = discover(fixture_dll, 'broken')
        assert 'Reaching Approved requires Approve.' in broken
        assert 'Reaching Approved requires Approve(Manager).' not in broken
        assert 'Approved is reachable without Approve(Manager) via [Submit(Invoice), Approve(Clerk)]' in output
        levels, output = discover(fixture_dll, 'review')
        assert 'Reaching Approved requires Sign.' in levels
        assert 'Reaching Approved requires Sign(Senior).' not in levels and 'via [Sign(42)]' in output
        both, _ = discover(fixture_dll, 'countersign')
        assert 'Reaching Approved requires Approve(Clerk).' in both
        assert 'Reaching Approved requires Approve(Manager).' in both
        for method in ['send', 'joint', 'save']:
            none, output = discover(fixture_dll, method)
            assert not none and 'Incomplete' in output, output
    else:
        start_kind = 'first union case' if project == 'histories-unions' else 'named zero value'
        assert f'From Pending ({start_kind}, confirm the start)' in output
        assert 'Cancelled is terminal.' in facts
        assert 'Shipped can only be entered from Paid.' in facts
        assert 'Pay is idempotent on reachable states.' in facts
        assert 'Reaching Shipped requires Pay.' in facts
        assert 'Retry is idempotent on reachable states.' not in facts  # never changes state
        if ext == 'cs':
            assert 'Invalid is unreachable.' in facts
            alternate, output = discover(dll, 'Alternate')
            assert 'Reaching Shipped requires Pay.' not in alternate
            assert 'Shipped is reachable without Pay via [42, Ship]' in output
            twice, _ = discover(dll, 'Twice')
            assert 'Pay is idempotent on reachable states.' not in twice
            wide, _ = discover(dll, 'Wide')
            assert 'Reaching Shipped requires Pay.' not in wide
            assert 'Shipped can only be entered from Paid.' not in wide
            assert 'Shipped is terminal.' in wide
        closed, output = discover(dll, name, '--suggest-initial', 'Cancelled')
        assert 'From Cancelled (selected start)' in output
        assert 'Shipped is unreachable.' in closed and 'Shipped is terminal.' not in closed
        assert 'Reaching Shipped requires Pay.' not in closed
        missing, output = discover(dll, name, '--suggest-initial', 'Missing')
        assert not missing and 'Incomplete' in output and 'Unknown initial state' in output
        broken, output = discover(work / project / 'Specs.dll', 'Broken' if ext == 'cs' else 'broken')
        assert 'Reaching Shipped requires Pay.' not in broken and 'Cancelled is terminal.' not in broken
        assert 'Shipped is reachable without Pay via [Cancel, Retry, Ship]' in output

    # Attribute and expression names need source escapes. In an idempotence
    # draft the call must still refer to the transition, even for cmd/after.
    drafts = list(facts.values())
    if project in ('histories', 'histories-fsharp'):
        for transition in (('event', 'cmd') if ext == 'cs' else ('mod', 'after')):
            escaped, output = discover(dll, transition)
            assert len(escaped) == 4 and 'new is terminal.' in escaped, output
            drafts.extend(escaped.values())
    verified = run(build(drafts))
    checks = [json.loads(line.removeprefix('PROVE_EDITOR ')) for line in verified.splitlines()
              if line.startswith('PROVE_EDITOR ')]
    # Current F# builds can also emit constructor obligations.
    assert all(c['proved'] for c in checks), verified
    checks = [c for c in checks if c['name'] != '.ctor']
    for width in [32, 64]:
        completed = [c for c in checks if c['width'] == width]
        assert len(completed) == len(drafts) and all(c['proved'] and c['result'] == 'proved (all finite histories)'
                                                    for c in completed), verified
    print(f'ok   {project} discovered and rechecked {len(drafts)} workflow specs at both widths')

# NoEquality unions can still have graph facts, but equality drafts would not compile.
output = run(work / 'histories-unions/Specs.dll', '--only', 'advance', '--suggest', '--suggest-specs')
assert 'Reaching Green requires Tick.' in output and '[<StateMachine' not in output, output

unlock, output = discover(work / 'histories-unions/Specs.dll', 'unlock', '--suggest-initial', 'Closed')
assert 'Reaching Open requires Unlock(true).' in unlock and 'Unlock(false)' not in output
for method in ['invalid', 'toggle']:
    facts, output = discover(work / 'histories-unions/Specs.dll', method)
    assert not facts and 'Incomplete' in output, output

facts, output = discover(work / 'histories-unions/Specs.dll', 'mapStep')
assert 'Shipped is unreachable.' in facts and 'Cancelled is unreachable.' in facts, output
assert 'Paid is unreachable.' not in facts, output

dll = work / 'histories/Specs.dll'
facts, output = discover(dll, 'Hardware')
assert not facts and 'Incomplete' in output and 'IsSupported = false' in output, output
for method in ['Writes', 'Throws', 'Restricted', 'Next']:
    facts, output = discover(dll, method)
    assert not facts and 'Incomplete' in output, output
assert 'No named zero state' in output
assert discover(dll, 'Next', '--suggest-initial', 'Ready')[0]
run(dll, '--suggest-initial', 'Pending', code=2)
run(dll, '--suggest-specs', code=2)
run(dll, '--suggest', '--suggest-initial', code=2)
small = run(dll, '--only', 'Apply', '--suggest', '--suggest-budget', '1')
assert 'Incomplete' in small and '  Invariant  ' not in small

# The state and seen-flag forms have no command parameter. They cannot
# disambiguate overloads sharing the same state. Edge specs still can.
overloads = work / 'overloaded-workflows'
overloads.mkdir(exist_ok=True)
template = (root / 'tests/histories/Specs.csproj').read_text()
(overloads / 'Specs.csproj').write_text(template.replace('../../annotations/', str(root / 'annotations') + '/'))
source = """
static class Lamp
{
    enum State { Off, On }
    enum Switch { Up, Down }
    enum Dial { Left, Right }
    static State Set(State state, Switch command) => command == Switch.Up ? State.On : state;
    static State Set(State state, Dial command) => command == Dial.Left ? State.Off : state;
"""

def overloaded_dll(drafts, extra=''):
    (overloads / 'Lamp.cs').write_text(source + extra + '\n'.join(drafts) + '\n}\n')
    subprocess.run(['dotnet', 'build', overloads, '-c', 'Release', '-o', overloads / 'out', '-v:q'], check=True)
    return overloads / 'out/Specs.dll'

output = run(overloaded_dll([]), '--only', 'Set', '--suggest', '--suggest-specs', '--suggest-budget', '5000')
methods = [json.loads(line.removeprefix('PROVE_SUGGEST ')) for line in output.splitlines()
           if line.startswith('PROVE_SUGGEST ')]
assert len(methods) == 2, output
facts = {a['text']: a.get('spec') for row in methods for a in row['advice'] if a['level'] == 'Invariant'}
assert facts['On is unreachable.'] is None and facts['Reaching On requires Up.'] is None, facts
assert 'Switch cmd' in facts['On is terminal.'] and 'Dial cmd' in facts['Off is terminal.'], facts
drafts = [a['spec'] for row in methods for a in row['advice'] if a.get('spec')]
output = run(overloaded_dll(drafts))
verified = [json.loads(line.removeprefix('PROVE_EDITOR ')) for line in output.splitlines()
            if line.startswith('PROVE_EDITOR ')]
for width in (32, 64):
    rows = [row for row in verified if row['width'] == width]
    assert len(rows) == len(drafts) and all(row['proved'] and row['result'] == 'proved (all finite histories)'
                                            for row in rows), output
print('ok   overloaded transitions keep facts and only draft unambiguous specs')


# nameof(State.Off) and nameof(Off) both become "Off" in the attribute.
output = run(overloaded_dll([], '    static State Off() => State.On;\n'),
             '--only', 'Set', '--suggest', '--suggest-specs', '--suggest-budget', '5000')
assert 'On is terminal.' in output and 'Off is terminal.' in output and '[StateMachine' not in output, output
print('ok   ambiguous initial states keep facts and omit drafts')
