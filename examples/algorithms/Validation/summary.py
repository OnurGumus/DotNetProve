"""Show failures and unresolved checks even when a process exits successfully."""
from pathlib import Path
import json, re
root = Path(__file__).resolve().parent
results = root/'results'
def read(name):
    return json.loads((results/name).read_text())

proof = (root/'Proof.cs').read_text()
names = list(json.loads((root/'mutations.json').read_text()))
controls = {'Mirror','Reverse','Remove','Move'}
runtime = read('Release-runtime.json')
mutants = read('Mutant-runtime.json')
lines = ['# Case results', '', 'Each pair shows 32-bit then 64-bit verdicts. A wall timeout leaves both unresolved. Runtime counts are independent of proof verdicts.', '']
for report in ['verdicts','assisted','syntax']:
    path = results/(report+'.json')
    if not path.exists(): continue
    data = read(path.name)
    rows = {(r['config'],r['case']):r for r in data}
    assert len(rows) == len(data)
    def status(c,n):
        row = rows.get((c,n))
        if not row: return 'missing'
        if row['error']: return str(row['error'])
        checks = row['checks']
        assert all(x['method']=='Check'+n and not x['expectedFailure'] for x in checks)
        if sorted(x['width'] for x in checks) != [32,64]: return 'incomplete'
        return ' / '.join(x['status'] for x in sorted(checks,key=lambda x:x['width']))
    lines.extend(['## '+report.title(), '', '| Case | Original | Faulty | Runtime checks | Faulty failures | First runtime witness |',
                  '| --- | --- | --- | ---: | ---: | --- |'])
    for n in names:
        if report != 'verdicts' and ('Release',n) not in rows: continue
        correct, bad = status('Release',n), status('Mutant',n)
        if 'proved' in bad or 'refuted' in correct: print('INVESTIGATE',report,n,correct,bad)
        label = n + (' (control)' if n in controls else '')
        counts = f"{runtime[n]['Cases']} | {mutants[n]['Failures']} | `{mutants[n]['Witness']}`" if report == 'verdicts' else '— | — | —'
        lines.append(f'| {label} | {correct} | {bad} | {counts} |')
    lines.append('')
lines += ['## Spec size', '', 'Counts use the original proof file. Statements count semicolons in each spec body. The preorder helper is separate.', '',
          '| Case | Assumptions | Statements |', '| --- | ---: | ---: |']
for n,body in re.findall(r'static bool Check(\w+)\(.*?\)\n    {\n(.*?)\n    }',proof,re.S):
    lines.append(f"| {n} | {body.count('Prove.Assume(')} | {body.count(';')} |")
(results/'cases.md').write_text('\n'.join(lines)+'\n')
