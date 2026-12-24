"""Build, replay, then measure the frozen cases against a single checkout prover."""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import time

from prepare import build, cases, configs, root

sys.path.insert(0, str(root.parent/'Validation'))
os.environ.setdefault('CASE_SECONDS', '15')
import evaluate
os.chdir(root)  # The shared driver selects its own suite on import.

out = root/'results'
stalls = ('FirstNegative', 'InitialZeros')


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + '\n')


def inputs():
    files = ['Algorithms.cs', 'Proof.cs', 'Replay.cs', 'mutations.json', 'Transfer.csproj',
             '../Directory.Build.props', '../../../annotations/Prove.cs', 'obj/FaultA.cs', 'obj/FaultB.cs']
    return {file: hashlib.sha256((root/file).read_text().encode()).hexdigest() for file in files}


def replay(config):
    command = ['dotnet', evaluate.dll(config, 'Transfer')]
    data = json.loads(subprocess.check_output(command + [config], text=True, timeout=60))
    if config == 'FaultB':
        for name in stalls:
            # The edit i += 0 leaves the entire state unchanged on [0].
            # Observe the stall in isolation. A runtime deadline never scores
            # a refutation, even for these two deliberately infinite loops.
            try:
                subprocess.run(command + ['stall', name], capture_output=True, timeout=2)
            except subprocess.TimeoutExpired as exc:
                if (exc.stdout or b'').strip() != b'ready':
                    raise RuntimeError('No stall handshake for '+name)
            else:
                raise RuntimeError('Expected unchanged cursor in '+name)
            data[name] = dict(Cases=0, Failures=0, First='[0] (stalled)', stalled=True)
    if set(data) != set(cases):
        raise ValueError('Incomplete replay in '+config)
    for name, row in data.items():
        if row.get('stalled'):
            continue
        if not row['Cases'] or bool(row['Failures']) != (config != 'Release'):
            raise ValueError((config, name, row))
    save(out/(config+'.json'), data)


def measure(job):
    start = time.monotonic()
    row = evaluate.run(job, project='Transfer')
    row['wallMs'] = round((time.monotonic() - start) * 1000)
    save(out/(job[0]+'-'+job[1]+'.json'), row)
    return row


def main():
    out.mkdir(exist_ok=True)
    evaluate.tool = Path(os.environ.get('PROVER_DLL', evaluate.tool)).resolve()
    baseline = json.loads((root/'baseline.json').read_text())
    build()
    if inputs() != baseline['sources']:
        raise ValueError('The benchmark inputs differ from the frozen sources')
    env = dict(tool=evaluate.digest(evaluate.tool), sources=inputs(), sdk=subprocess.check_output(
        ['dotnet', '--version'], text=True).strip(), platform=platform.platform(),
        solver=subprocess.check_output([evaluate.solver, '--version'], text=True).strip(),
        querySeconds=evaluate.seconds, budgetMs=evaluate.budget_ms, wallSeconds=evaluate.wall)
    print('Matches first prover binary:', env['tool'] == baseline['tool'], flush=True)
    # Keep a partial run from being scored with an older set of verdicts.
    (out/'in-progress').touch()
    save(out/'environment.json', env)
    for config in configs:
        replay(config)
    print('All runtime controls validated', flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        rows = list(pool.map(measure, [(c, n) for n in cases for c in configs]))
    if evaluate.digest(evaluate.tool) != env['tool'] or inputs() != env['sources']:
        raise ValueError('Prover or sources changed during measurement')
    save(out/'verdicts.json', rows)
    (out/'in-progress').unlink()
    from score import report
    return report(out)


if __name__ == '__main__':
    sys.exit(main())
