"""Show failures and unresolved checks even when a process exits successfully."""
from pathlib import Path
import argparse, json, re
from reporting import outcome, unresolved, verdict
root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--holdout', action='store_true', help='Summarize the separate generalization cases')
if parser.parse_args().holdout:
    root = root.parent/'Holdout'
results = root/'results'
def read(name):
    return json.loads((results/name).read_text())

proof = (root/'Proof.cs').read_text()
names = list(json.loads((root/'mutations.json').read_text()))
controls = {'Mirror','Reverse','Remove','Move'}
runtime = read('Release-runtime.json')
mutants = read('Mutant-runtime.json')
lines = ['# Case results', '', 'Each pair shows 32-bit then 64-bit verdicts. An expired budget or missing width leaves that check unresolved. Runtime counts are independent of proof verdicts.', '']
for report in ['verdicts','assisted','syntax']:
    path = results/(report+'.json')
    if not path.exists(): continue
    data = read(path.name)
    rows = {(r['config'],r['case']):r for r in data}
    assert len(rows) == len(data)
    def status(c,n):
        row = rows.get((c,n))
        if row:
            assert all(x['method']=='Check'+n and not x['expectedFailure'] for x in row['checks'])
        return verdict(row)
    lines.extend(['## '+report.title(), '', '| Case | Original | Faulty | Runtime checks | Faulty failures | First runtime witness |',
                  '| --- | --- | --- | ---: | ---: | --- |'])
    for n in names:
        if report != 'verdicts' and ('Release',n) not in rows: continue
        correct, bad = status('Release',n), status('Mutant',n)
        if any(outcome(check) == unexpected
               for config, unexpected in [('Release', 'refuted'), ('Mutant', 'proved')]
               for check in rows.get((config,n), {}).get('checks', [])):
            print('INVESTIGATE',report,n,correct,bad)
        label = n + (' (control)' if n in controls else '')
        counts = f"{runtime[n]['Cases']} | {mutants[n]['Failures']} | `{mutants[n]['Witness']}`" if report == 'verdicts' else '— | — | —'
        lines.append(f'| {label} | {correct} | {bad} | {counts} |')
    lines.append('')
    lines.extend(unresolved(data))
note = ' The preorder helper is separate.' if root.name == 'Validation' else ''
lines += ['## Spec size', '', 'Counts use the original proof file. Statements count semicolons in each spec body.' + note, '',
          '| Case | Assumptions | Statements |', '| --- | ---: | ---: |']
for n,body in re.findall(r'static bool Check(\w+)\(.*?\)\n    {\n(.*?)\n    }',proof,re.S):
    lines.append(f"| {n} | {body.count('Prove.Assume(')} | {body.count(';')} |")
(results/'cases.md').write_text('\n'.join(lines)+'\n')
