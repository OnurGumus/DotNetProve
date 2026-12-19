"""Run every named property on two builds with the identical proof file."""
import argparse, concurrent.futures, hashlib, json, os, platform, signal, subprocess, sys
from pathlib import Path
from mutate import mutate

os.chdir(Path(__file__).resolve().parent)
repo = Path(__file__).resolve().parents[3]
tool = repo / 'src/DotNetProve/bin/Release/net10.0/DotNetProve.dll'
solver = os.getenv('Z3', 'z3')
out = Path('results')
out.mkdir(exist_ok=True)
names = list(json.loads(Path('mutations.json').read_text()))
configs = ['Release', 'Mutant']
seconds = int(os.getenv('QUERY_SECONDS', '3'))
wall = int(os.getenv('CASE_SECONDS', '45'))

def save(name, data):
    text = json.dumps(data, indent=2)
    for folder in ('obj/assisted/', 'obj/syntax/', ''):
        text = text.replace(str(Path(__file__).resolve().parent) + '/' + folder, '')
    (out / name).write_text(text + '\n')

def digest(file):
    return hashlib.sha256(Path(file).read_bytes()).hexdigest()

def dll(c):
    return f'bin/{c}/net10.0/Validation.dll'

def run(spec):
    c, name = spec
    command = ['dotnet', str(tool), dll(c), '--only', 'Check'+name, '--widths', '32,64',
               '--jobs', '2', '--timeout', str(seconds), '--z3', solver, '--report', 'json']
    proc = subprocess.Popen(command, start_new_session=True, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE)
    try:
        raw, err = proc.communicate(timeout=wall)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        proc.communicate()
        print(c, name, 'wall timeout', flush=True)
        return dict(config=c, case=name, error='wall timeout', checks=[])
    try:
        data = json.loads(raw)
    except ValueError:
        data = dict(error=err or raw or f'process exit {proc.returncode}', checks=[])
    for item in data['checks']:
        src = item.get('source')
        if src: src['file'] = Path(src['file']).name
    print(c, name, [x['status'] for x in data['checks']], flush=True)
    return dict(config=c, case=name, error=data.get('error'), checks=data['checks'])

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--quick', action='store_true', help='Omit the four slow array proofs')
    quick = parser.parse_args().quick
    arrays = {'FirstDescent', 'RightmostMax', 'LowerBound', 'Peak'}
    verified = {'Middle', 'RotateOne', 'InsertionSort', 'Median', 'SaturatingAdd',
                'Reverse', 'Mirror', 'Remove', 'Move'}
    selected = [n for n in names if not quick or n not in arrays]
    mutate()
    files = ['Algorithms.cs','Proof.cs','../../../annotations/Prove.cs','mutations.json','Replay.cs','Validation.csproj','obj/Mutant.cs']
    metadata = dict(tool=digest(tool), sources={f:digest(f) for f in files}, platform=platform.platform(),
        sdk=subprocess.check_output(['dotnet','--version'],text=True).strip(),
        z3=subprocess.check_output([solver,'--version'],text=True).strip(),
        git=subprocess.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip(),
        dirty=bool(subprocess.check_output(['git','-C',repo,'status','--porcelain'])),
        querySeconds=seconds, wallSeconds=wall)
    save('environment.json',metadata)
    for c in configs:
        subprocess.run(['dotnet','build','-c',c,'-v','quiet','-p:UseSharedCompilation=false'],check=True)
        runtime = json.loads(subprocess.check_output(['dotnet',dll(c)],text=True,timeout=60))
        save(c+'-runtime.json',runtime)
        assert set(runtime) == set(names)
        for name, row in runtime.items():
            assert row['Cases'] > 0 and (row['Failures'] > 0) == (c == 'Mutant'), (c,name,row)
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        rows = list(pool.map(run, [(c,n) for c in configs for n in selected]))
    save('verdicts.json',rows)
    assert digest(tool) == metadata['tool']
    bad = []
    for row in rows:
        c, n, checks = row['config'],row['case'],row['checks']
        if row['error'] or sorted(x['width'] for x in checks) != [32,64]:
            bad.append((c,n,'missing verdict',row['error']))
        for x in checks:
            if x['method'] != 'Check'+n or x['expectedFailure'] or x['diagnostics']:
                bad.append((c,n,'inspect check',x['diagnostics']))
            if n in verified and x['status'] != ('proved' if c == 'Release' else 'refuted'):
                bad.append((c,n,x['width'],'unexpected verdict',x['status']))
            if (c == 'Mutant' and x['status'] == 'proved') or (c == 'Release' and x['status'] == 'refuted'):
                bad.append((c,n,x['width'],x['status']))
    if bad:
        print('Review required', bad)
        sys.exit(1)
    print('Evaluation complete. Review skipped and inconclusive verdicts separately.')

if __name__ == '__main__':
    main()
