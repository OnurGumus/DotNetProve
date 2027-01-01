"""Cross-check schedule reductions against raw shuffles and the original DFS."""
from itertools import combinations, permutations, product
from pathlib import Path
import os
import re
import subprocess
import sys

work = Path(sys.argv[1]).resolve()
root = Path(__file__).resolve().parents[1]
dest = work / 'concurrency-enumeration'
dest.mkdir(exist_ok=True)
(dest / 'Specs.csproj').write_text("""<Project Sdk="Microsoft.NET.Sdk">
    <PropertyGroup><TargetFramework>net10.0</TargetFramework></PropertyGroup>
</Project>""")
(dest / 'Prove.cs').write_text((root / 'annotations/Prove.cs').read_text())

# A and B each read the starting value, write their own increment, then
# read again. The last read can see the other worker's update.
reachable = set()
for positions in combinations(range(6), 3):
    step, old, result = [0, 0], [0, 0], [0, 0]
    value = 0
    for i in range(6):
        worker = 0 if i in positions else 1
        if step[worker] == 0:
            old[worker] = value
        elif step[worker] == 1:
            value = old[worker] + (1 if worker == 0 else 2)
        else:
            result[worker] = value
        step[worker] += 1
    reachable.add((*result, value))

source = ['''using System.Threading;
using System.Threading.Tasks;
sealed class Pair
{
    public int Value;
    public int A() { int old = Value; Value = old + 1; return Value; }
    public int B() { int old = Value; Value = old + 2; return Value; }

    public async Task<int> AsyncA() { int old = Value; await Task.Yield(); Value = old + 1; return Value; }
    public async Task<int> AsyncB() { int old = Value; await Task.Yield(); Value = old + 2; return Value; }

    public int X, Y;
    public int ReadX() { int old = X; Y = 1; return 2 * old + X; }
    public int ReadY() { int old = Y; System.Threading.Interlocked.Exchange(ref X, 1); return 2 * old + Y; }

    public int VolatileA() { int old = Volatile.Read(ref Value); Volatile.Write(ref Value, old + 1); return Volatile.Read(ref Value); }
    public int VolatileReadX() { int old = Volatile.Read(ref X); Volatile.Write(ref Y, 1); return 2 * old + Volatile.Read(ref X); }
    public int VolatileReadY() { int old = Volatile.Read(ref Y); Volatile.Write(ref X, 1); return 2 * old + Volatile.Read(ref Y); }
''']
# Exclude one possible observation at a time. A missing schedule could
# otherwise leave the same first counterexample in the text snapshots.
expected = {}
for a, b, final in product(range(1, 4), repeat=3):
    name = f'Exclude{a}{b}{final}'
    expected[name] = (a, b, final) in reachable
    source.append(f'''    [ConcurrentProve]
    static bool {name}()
    {{
        var pair = new Pair();
        var (a, b) = Prove.Concurrent(pair.A, pair.B);
        return a != {a} || b != {b} || pair.Value != {final};
    }}''')
    # A volatile access must still conflict with B's plain ones.
    volatile = f'Volatile{a}{b}{final}'
    expected[volatile] = expected[name]
    source.append(f'''    [ConcurrentProve]
    static bool {volatile}()
    {{
        var pair = new Pair();
        var (a, b) = Prove.Concurrent(pair.VolatileA, pair.B);
        return a != {a} || b != {b} || pair.Value != {final};
    }}''')
    # Yield adds no shared effects. The same observations must be
    # reachable with the saved values carried across suspension.
    task = f'Await{a}{b}{final}'
    expected[task] = expected[name]
    source.append(f'''    [ConcurrentProve]
    static bool {task}()
    {{
        var pair = new Pair();
        var (a, b) = Prove.ConcurrentAsync(pair.AsyncA, pair.AsyncB);
        return a != {a} || b != {b} || pair.Value != {final};
    }}''')
    # A failure also needs a particular initial value. The two workers
    # must share the same symbolic input, even at the signed boundary.
    symbolic = f'Symbolic{a}{b}{final}'
    expected[symbolic] = expected[name]
    source.append(f'''    [ConcurrentProve]
    static bool {symbolic}(int start)
    {{
        var pair = new Pair {{ Value = start }};
        var (a, b) = Prove.Concurrent(pair.A, pair.B);
        return start != int.MinValue || a != int.MinValue + {a}
            || b != int.MinValue + {b} || pair.Value != int.MinValue + {final};
    }}''')
# A's inner exit leaves the outer acquisition in place. B can acquire
# before A (0), fail during A (-1), or acquire after A (2). Observing 1
# would expose an early release. A must still own the gate after reentry.
source.append('''
    sealed class NestedGate
    {
        readonly object gate = new();
        int value;

        public bool Hold()
        {
            Monitor.Enter(gate);
            bool taken = false;
            Monitor.TryEnter(gate, ref taken);
            value = 1;
            if (taken) Monitor.Exit(gate);
            bool mine = Monitor.IsEntered(gate);
            value = 2;
            Monitor.Exit(gate);
            return taken && mine;
        }

        public int Observe()
        {
            if (!Monitor.TryEnter(gate)) return -1;
            int seen = value;
            Monitor.Exit(gate);
            return seen;
        }
    }''')
for held, seen in product((False, True), range(-1, 3)):
    name = f'NestedGate{int(held)}{seen + 1}'
    expected[name] = held and seen in (-1, 0, 2)
    source.append(f'''    [ConcurrentProve]
    static bool {name}()
    {{
        var pair = new NestedGate();
        var (owns, observed) = Prove.Concurrent(pair.Hold, pair.Observe);
        return owns != {str(held).lower()} || observed != {seen};
    }}''')
# Independent reads, then conflicting writes, then reads again. A sleep
# set must allow the later conflicts, preserving each worker's local old.
cross = set()
for positions in combinations(range(6), 3):
    a_read, a_write, a_last = positions
    b_read, b_write, b_last = (i for i in range(6) if i not in positions)
    cross.add((2 * (b_write < a_read) + (b_write < a_last),
               2 * (a_write < b_read) + (a_write < b_last)))
for a, b in product(range(4), repeat=2):
    for kind in ('', 'Volatile'):
        name = f'{kind}Cross{a}{b}'
        expected[name] = (a, b) in cross
        source.append(f'''    [ConcurrentProve]
    static bool {name}()
    {{
        var pair = new Pair();
        var (a, b) = Prove.Concurrent(pair.{kind}ReadX, pair.{kind}ReadY);
        return a != {a} || b != {b};
    }}''')
# Each worker reads its own field and writes the next field in a ring.
# Enumerate all 90 / 2,520 event orders respecting each read before its
# write. Check every tuple of observed values, including impossible ones.
source.append('    public int Z, W;')
for n in (3, 4):
    fields = 'XYZW'[:n]
    outcomes = set()
    for times in permutations(range(2 * n)):
        reads, writes = times[:n], times[n:]
        if all(read < write for read, write in zip(reads, writes)):
            outcomes.add(tuple(int(writes[i-1] < read) for i, read in enumerate(reads)))
    for kind, read, write in [('', '{0}', '{0} = 1'), ('Volatile', 'Volatile.Read(ref {0})', 'Volatile.Write(ref {0}, 1)')]:
        methods = []
        for i, field in enumerate(fields):
            name = f'{kind}Relay{n}_{i}'
            methods.append(f'pair.{name}')
            source.append(f'    public int {name}() {{ int old = {read.format(field)}; {write.format(fields[(i+1)%n])}; return old; }}')
        for bits in product(range(2), repeat=n):
            name = f'{kind}Ring{n}' + ''.join(map(str, bits))
            expected[name] = bits in outcomes
            different = ' | '.join(f'(v.Item{i+1} != {bit})' for i, bit in enumerate(bits))
            source.append(f'''    [ConcurrentProve]
    static bool {name}()
    {{
        var pair = new Pair();
        var v = Prove.Concurrent({', '.join(methods)});
        return {different};
    }}''')
(dest / 'Pair.cs').write_text('\n'.join(source) + '\n}')
out = work / 'concurrency-compiled'
subprocess.run(['dotnet', 'build', dest, '-c', 'Release', '-o', out, '-v', 'quiet'], check=True)


def report(dll, reduce):
    run = subprocess.run(['dotnet', work / 'tool/DotNetProve.dll', dll, '--report', 'text'],
                         env=dict(os.environ, DOTNETPROVE_CONCURRENT_REDUCTION=str(int(reduce))),
                         text=True, capture_output=True)
    assert run.returncode == 1, (run.stdout, run.stderr)
    return [re.sub(r' \[\d+ ms\]$', '', line) for line in run.stdout.splitlines()]


lines = report(out / 'Specs.dll', True)
raw = report(out / 'Specs.dll', False)
assert len(lines) == len(raw)
for reduced, original in zip(lines, raw):
    if original.startswith(('FAIL Ring4', 'FAIL VolatileRing4')) and 'exploration limit' in original:
        continue  # 2,520 raw schedules exceed the 512-path budget
    assert reduced == original, (original, reduced)
actual = {}
for line in lines:
    match = re.match(r'(ok|FAIL)\s+((?:Exclude|Await|Symbolic|NestedGate|Volatile|(?:Volatile)?(?:Cross|Ring))\d+) ', line)
    assert match and match[2] not in actual, line
    failed = match[1] == 'FAIL'
    if match[2].startswith('Await') and failed:
        assert line.count('awaits Task.Yield') == 2 and line.count('resumes') == 2, line
    if 'Ring' in match[2] and not failed:
        assert f'{match[2].split("Ring")[1][0]} workers, sequential consistency' in line, line
    if match[2].startswith('Symbolic'):
        if failed:
            assert re.search(r'when start = -2147483648, schedule = \[[AB] reads Value = -2147483648,', line), line
        else:
            assert 'proved (all allowed inputs, all interleavings' in line, line
    else:
        assert ('when schedule = [' if failed else 'proved (all interleavings') in line, line
    actual[match[2]] = failed
assert actual == expected, (actual, expected)
print(f'ok   concurrent schedules ({len(expected)} checks against raw orders for 2, 3 and 4 workers)')

# Compare all existing failures (including lock cycles and runtime errors)
# with reductions disabled. Only the large examples should change status.
for project, improved in [
    ('concurrency', {'RepeatedIncrements', 'IndependentFields', 'IndependentVolatile', 'SharedAtomic', 'AsyncFourLost', 'FourConnections',
                     'FourLocked', 'FourCycle', 'FourOrdered'}),
    ('concurrency-fsharp', {'sharedAtomic'}),
]:
    dll = work / project / 'Specs.dll'
    before = report(dll, False)
    after = report(dll, True)
    changed = set()
    assert len(before) == len(after), project
    for original, reduced in zip(before, after):
        if original == reduced:
            continue
        name = original.split()[1]
        assert 'skipped: [ConcurrentProve] exploration limit' in original, (original, reduced)
        if name == 'FourCycle':
            assert ': deadlock:' in reduced and 'D waits for' in reduced, reduced
        elif name == 'AsyncFourLost':
            assert ': returns false' in reduced and reduced.count('awaits Task.Yield') == 4, reduced
        elif name == 'FourConnections':
            assert ': returns false' in reduced and 'D reads Active' in reduced, reduced
        else:
            assert reduced.startswith(f'ok   {name} ') and ': proved (' in reduced, reduced
        changed.add(name)
    assert changed == improved, (project, changed)
    print(f'ok   {project} reductions (resolved {len(changed)} previously skipped, other reports unchanged)')

# In Debug, F# can keep the body of lock as an FSharpFunc. Its Invoke
# must remain interruptible, including when it tries to take another lock.
debug = work / 'concurrency-fsharp-debug'
subprocess.run(['dotnet', 'build', root / 'tests/concurrency-fsharp', '-c', 'Debug', '-o', debug,
                '-v', 'quiet'], check=True)

def debug_report(folder):
    run = subprocess.run(['dotnet', work / 'tool/DotNetProve.dll', folder / 'Specs.dll', '--report', 'text',
                          '--widths', '32,64'], text=True, capture_output=True)
    assert run.returncode == 1, (run.stdout, run.stderr)
    return run.stdout


report_debug = debug_report(debug)
# SDK 10 can emit TaskBuilder.Run with closures instead of MoveNext in
# Debug. Keep the unoptimized lock checks below. For this compiler shape
# also build with task lowering enabled and check every await and resume.
tasks = report_debug
dynamic = 'skipped: [ConcurrentProve] unsupported worker call to Microsoft.FSharp.Control.TaskBuilderModule::get_task'
if dynamic in report_debug and subprocess.check_output(['dotnet', '--version'], text=True).startswith('10.'):
    lowered = work / 'concurrency-fsharp-debug-tasks'
    subprocess.run(['dotnet', 'build', root / 'tests/concurrency-fsharp', '-c', 'Debug', '-p:Optimize=true',
                    '--artifacts-path', work / 'debug-tasks-build', '-o', lowered, '-v', 'quiet'], check=True)
    tasks = debug_report(lowered)
    print('ok   built F# Debug task state machines with optimization enabled')

for width in [32, 64]:
    assert f'ok   asyncAtomic (nint {width}): proved (all interleavings' in tasks, tasks
    assert f'ok   asyncSymbolic (nint {width}): proved (all allowed inputs' in tasks, tasks
    line, = [line for line in tasks.splitlines() if line.startswith(f'FAIL asyncLostUpdate (nint {width}):')]
    for worker in 'AB':
        assert re.search(fr'{worker} reads count = 0.*{worker} awaits Task.Yield.*{worker} resumes.*{worker} writes count = 1', line), line
    assert f'ok   threeClaims (nint {width}): proved (all interleavings, 3 workers' in report_debug, report_debug
    assert f'ok   fourResults (nint {width}): proved (all allowed inputs, all interleavings, 4 workers' in report_debug, report_debug
    assert f'ok   fourAtomic (nint {width}): proved (all interleavings, 4 workers' in report_debug, report_debug
    assert f'FAIL threeCycle (nint {width}): deadlock:' in report_debug, report_debug
    assert f'ok   sharedAtomic (nint {width}): proved (all interleavings' in report_debug, report_debug
    assert f'ok   locked (nint {width}): proved (all interleavings' in report_debug, report_debug
    line, = [line for line in report_debug.splitlines() if line.startswith(f'FAIL oppositeOrder (nint {width}):')]
    assert 'deadlock:' in line and 'held by A' in line and 'held by B' in line and 'schedule = [' in line, line
    assert f'ok   cannotOverdrawLocked (nint {width}): proved (all allowed inputs, all interleavings' in report_debug, report_debug
    line, = [line for line in report_debug.splitlines() if line.startswith(f'FAIL orderCanChange (nint {width}):')]
    assert 'deadlock:' in line and 'when reverse order = true, schedule = [' in line, line
print('ok   F# debug locks, symbolic withdrawals and deadlock schedules at both widths')
