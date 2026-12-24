"""Run every named property on two builds with the identical proof file."""
import argparse, concurrent.futures, hashlib, json, os, platform, signal, subprocess, sys
from functools import partial
from pathlib import Path
from mutate import mutate
from reporting import outcome

os.chdir(Path(__file__).resolve().parent)
repo = Path(__file__).resolve().parents[3]
tool = repo / 'src/DotNetProve/bin/Release/net10.0/DotNetProve.dll'
solver = os.getenv('Z3', 'z3')
out = Path('results')
out.mkdir(exist_ok=True)
configs = ['Release', 'Mutant']
seconds = int(os.getenv('QUERY_SECONDS', '3'))
wall = int(os.getenv('CASE_SECONDS', '45'))
if wall <= 0:
    raise ValueError("CASE_SECONDS must be positive")
# Allow the CLI to cancel solver work and finish writing both widths.
budget_ms = wall * 1000 - min(5000, wall * 200)

def save(name, data):
    text = json.dumps(data, indent=2)
    for folder in ('obj/assisted/', 'obj/syntax/', ''):
        text = text.replace(str(Path(__file__).resolve().parent) + '/' + folder, '')
    (out / name).write_text(text + '\n')

def digest(file):
    return hashlib.sha256(Path(file).read_bytes()).hexdigest()

def dll(c, project):
    return f'bin/{c}/net10.0/{project}.dll'

def run(spec, project='Validation'):
    c, name = spec
    command = ['dotnet', str(tool), dll(c, project), '--only', 'Check'+name, '--widths', '32,64',
               '--jobs', '2', '--timeout', str(seconds), '--budget', str(budget_ms),
               '--z3', solver, '--report', 'json']
    proc = subprocess.Popen(command, start_new_session=True, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE)
    error = None
    try:
        raw, err = proc.communicate(timeout=wall)
    except subprocess.TimeoutExpired:
        # SIGTERM asks the CLI to flush finished checks, including those
        # waiting for an earlier width. Bound the grace period as well.
        error = 'wall timeout'
        proc.terminate()
        try:
            raw, err = proc.communicate(timeout=3)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            raw, err = proc.communicate()
    try:
        data = json.loads(raw)
    except ValueError:
        data = dict(error=err or raw or f'process exit {proc.returncode}', checks=[])
    error = error or data.get('error')
    if not error and (data.get('partial') or proc.returncode not in (0, 1)):
        error = f'incomplete report (exit {proc.returncode})'
    for item in data['checks']:
        src = item.get('source')
        if src: src['file'] = Path(src['file']).name
    print(c, name, [outcome(x) for x in data['checks']], *([error] if error else []), flush=True)
    return dict(config=c, case=name, error=error, checks=data['checks'])

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--holdout', action='store_true', help='Run the separate generalization cases')
    mode.add_argument('--quick', action='store_true', help='Omit the four array proofs')
    args = parser.parse_args()
    if args.holdout:
        os.chdir('../Holdout')
        out.mkdir(exist_ok=True)
    project = Path.cwd().name
    names = list(json.loads(Path('mutations.json').read_text()))
    arrays = {'FirstDescent', 'RightmostMax', 'LowerBound', 'Peak'}
    # Shape proofs report materialized inputs in the problem text.
    witnesses = {'Search':'preorder [', 'Insert':'preorder [', 'Flatten':'preorder [',
                 'SwapPairs':'chain of length ', 'Partition':'chain [',
                 'RotateLeft':'chain of length ', 'ReverseTail':'chain of length ',
                 'RemoveFirst':'chain of length ', 'ReverseTail':'chain of length ',
                 'ContainsTree':'preorder ['}
    selected = [n for n in names if not args.quick or n not in arrays]
    mutate()
    files = ['Algorithms.cs','Proof.cs','../../../annotations/Prove.cs','mutations.json','Replay.cs',project+'.csproj','obj/Mutant.cs']
    metadata = dict(tool=digest(tool), sources={f:digest(f) for f in files}, platform=platform.platform(),
        sdk=subprocess.check_output(['dotnet','--version'],text=True).strip(),
        z3=subprocess.check_output([solver,'--version'],text=True).strip(),
        git=subprocess.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip(),
        dirty=bool(subprocess.check_output(['git','-C',repo,'status','--porcelain'])),
        querySeconds=seconds, budgetMs=budget_ms, wallSeconds=wall)
    if args.holdout and metadata['sources'] != json.loads(Path('sources.json').read_text()):
        raise ValueError('Holdout inputs changed. Keep the first-run cases fixed.')
    save('environment.json',metadata)
    for c in configs:
        subprocess.run(['dotnet','build','-c',c,'-v','quiet','-p:UseSharedCompilation=false'],check=True)
        runtime = json.loads(subprocess.check_output(['dotnet',dll(c, project)],text=True,timeout=60))
        save(c+'-runtime.json',runtime)
        assert set(runtime) == set(names)
        for name, row in runtime.items():
            assert row['Cases'] > 0 and (row['Failures'] > 0) == (c == 'Mutant'), (c,name,row)
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        rows = list(pool.map(partial(run, project=project), [(c,n) for c in configs for n in selected]))
    save('verdicts.json',rows)
    assert digest(tool) == metadata['tool']
    assert all(digest(f) == h for f,h in metadata['sources'].items())
    bad = []
    for row in rows:
        c, n, checks = row['config'],row['case'],row['checks']
        if row['error'] or sorted(x['width'] for x in checks) != [32,64]:
            bad.append((c,n,'missing verdict',row['error']))
        for x in checks:
            if (x['method'] != 'Check'+n or x['expectedFailure'] or x['diagnostics']
                    or x['assumptions'] or x['opaqueAssumptions']):
                bad.append((c,n,'inspect check',x['diagnostics'],x['assumptions'],x['opaqueAssumptions']))
            if outcome(x) != ('proved' if c == 'Release' else 'refuted'):
                bad.append((c,n,x['width'],'unexpected verdict',outcome(x)))
            elif c == 'Mutant' and n in witnesses and any(
                    not p['message'].startswith(witnesses[n]) for p in x['problems']):
                bad.append((c,n,x['width'],'unconfirmed counterexample'))
    if bad:
        print('Review required', bad)
        sys.exit(1)
    print('Evaluation complete. Review skipped and inconclusive verdicts separately.')

if __name__ == '__main__':
    main()
