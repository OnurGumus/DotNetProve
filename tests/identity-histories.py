"""Check symbolic identity proofs and replay real values instead of snapshotting Z3's choice."""
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys

work = Path(sys.argv[1]).resolve()
fixture = Path(__file__).resolve().parent / 'histories-identities'
out = work / 'histories-identities'
subprocess.run(['dotnet', 'build', fixture, '-c', 'Release', '-o', out, '-v:q'], check=True)

def run(*args, code=0):
    proc = subprocess.run(['dotnet', work / 'tool/DotNetProve.dll', out / 'Specs.dll', '--report', 'msbuild', *args],
                          env=dict(os.environ, DOTNETPROVE_EDITOR='1'), text=True, capture_output=True, timeout=90)
    assert proc.returncode == code, (proc.stdout, proc.stderr)
    return proc.stdout

def rows(output, prefix):
    return [json.loads(line.removeprefix(prefix)) for line in output.splitlines() if line.startswith(prefix)]

witnesses = []
def check_witness(text):
    assert '[Submit(UserA), Reject(UserB), Reopen(UserC), Approve(UserA)]' in text, text
    match = re.search(r'IDs \[UserA = (\d+), UserB = (\d+), UserC = (\d+)\]', text)
    assert match and len(set(match.groups())) == 3, text
    witnesses.append(','.join(match.groups()))

checks = rows(run('--widths', '32,64', code=1), 'PROVE_EDITOR ')
assert all(c['proved'] for c in checks if c['name'] == '.ctor'), checks
checks = [c for c in checks if c['name'] != '.ctor']
for width in (32, 64):
    results = {c['name']: c['result'] for c in checks if c['width'] == width}
    assert len(results) == 8, results
    for name in ('separation', 'requiresSubmit', 'preservesRequester', 'emptyDraft'):
        assert results[name] == 'proved (all finite histories)', results
    for name in ('selfApproval', 'invalidEdge'):
        check_witness(results[name])
        assert 'Requester = UserA, Approver = UserA' in results[name]
    assert 'state invariant fails' in results['selfApproval'] and 'transition rule fails' in results['invalidEdge']
    assert 'history = [Submit(UserA), Approve(UserA)]' in results['rareBypass']
    assert 'UserA = 9223372036854775825' in results['rareBypass']
    assert 'history = [Submit(UserA)]' in results['lastId'] and 'UserA = 18446744073709551615' in results['lastId']

for method, initial in [('broken', 'start'), ('special', 'initial')]:
    report, = rows(run('--only', method, '--suggest', '--suggest-initial', initial, '--suggest-budget', '30000'),
                   'PROVE_SUGGEST ')
    assert all('When Status = Approved, Requester <> Approver.' not in a['text'] for a in report['advice'])
    violation, = [a['text'] for a in report['advice'] if a['level'] == 'Witness'
                  and a['text'].startswith('Status = Approved with Requester = Approver via ')]
    if method == 'broken':
        check_witness(violation)
    else:
        assert 'UserA = 9223372036854775825' in violation, violation

shutil.copyfile(fixture / 'Replay.fsx', out / 'Replay.fsx')
subprocess.run(['dotnet', 'fsi', '--exec', out / 'Replay.fsx', *witnesses], check=True, timeout=60)
print('ok   symbolic identities at both widths, refinement and concrete F# history replay')
