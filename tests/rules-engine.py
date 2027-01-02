"""Check RulesEngine conditions, including concrete replay with the upstream engine."""
import json
from pathlib import Path
import subprocess
import sys

work = Path(sys.argv[1]).resolve()
tool = ['dotnet', work / 'tool/DotNetProve.dll']
fixture = work / 'replay-rules'
policy = work / 'discounts.json'
sample = json.loads((Path(__file__).parents[1] / 'examples/rules-engine/discounts.json').read_text())
assert 'rules-engine' in subprocess.run([*tool, "--help"], capture_output=True, text=True).stdout


def workflow(*expressions):
    return dict(WorkflowName='Discounts', Rules=[
        dict(RuleName=f'r{i}', Expression=expr) for i, expr in enumerate(expressions)])


def run(data, code=0, *extra, model='Customers', text=False):
    policy.write_text(data if isinstance(data, str) else json.dumps(data))
    proc = subprocess.run([*tool, 'rules-engine', policy, '--input', fixture / (model + '.dll'),
                           '--type', 'Orders.Customer' if model == 'Customers' else 'Model',
                           '--report', 'text' if text else 'json', *extra],
                          capture_output=True, text=True, timeout=30)
    assert proc.returncode == code, (data, proc.returncode, proc.stdout, proc.stderr)
    if text:
        return proc.stdout or proc.stderr
    report = json.loads(proc.stdout)
    if 'results' not in report:
        assert code and report['status'] == 'unresolved' and report['reason'], report
        return report['reason']
    assert report['workflow'] == 'Discounts' and report['independentMembers']
    if report['status'] == 'unresolved':
        assert code == 1 and any(r['status'] == 'unresolved' and r['reason'] for r in report['results'])
        return report
    assert report['status'] == ('proved' if code == 0 else 'refuted'), report
    for r in report['results']:
        assert r['status'] in ('proved', 'refuted')
        assert (r['witness'] is not None) == (r['status'] == 'refuted' and r['check'] != 'reachability')
    return report


def replay(*customers):
    result = subprocess.run(['dotnet', fixture / 'Replay.dll', policy],
                            input=''.join(json.dumps(c) + '\n' for c in customers),
                            capture_output=True, text=True, timeout=30, check=True)
    return [json.loads(line) for line in result.stdout.splitlines()]


# Exactly one boundary value matches both rules. Replay the witness and neighbors.
bad = run(sample, 1)
assert bad['members'] == {'Amount': 'Int32'}
assert [r['status'] for r in bad['results']] == ['refuted', 'proved', 'proved', 'proved']
overlap = bad['results'][0]
assert overlap['witness'] == {'Amount': 1000}
assert overlap['matches'] == ['Standard', 'LargeOrder']
assert replay({'Amount': 999}, overlap['witness'], {'Amount': 1001}) == [
    ['Standard'], overlap['matches'], ['LargeOrder']]
assert 'refuted  no overlaps' in run(sample, 1, text=True)
assert len(run(sample, 0, '--checks', 'gaps,reachability')['results']) == 3

fixed = json.dumps(sample).replace('<=', '<')
assert all(r['status'] == 'proved' for r in run(fixed)['results'])
assert replay({'Amount': 1000}) == [['LargeOrder']]
gap = run(fixed.replace('>=', '>'), 1)['results'][1]
assert gap['witness'] == {'Amount': 1000} and gap['matches'] == []
assert replay(gap['witness']) == [[]]

# An impossible rule must be reported even alongside an overlap and a gap.
mixed = workflow('input1.IsMember AND input1.Amount == -2147483648',
                 'input1.Amount <= -2147483648 && input1.IsMember',
                 'input1.Amount > 2147483647', 'true')
mixed['Rules'][-1]['Enabled'] = False
report = run([mixed], 1)
assert report['disabled'] == ['r3'] and report['rules'] == ['r0', 'r1', 'r2']
assert [r['status'] for r in report['results']] == ['refuted', 'refuted', 'proved', 'proved', 'refuted']
assert report['results'][-1]['rule'] == 'r2'
overlap, gap = report['results'][:2]
assert overlap['witness'] == dict(Amount=-2147483648, IsMember=True)
assert replay(overlap['witness'], gap['witness']) == [overlap['matches'], []]

boolean = workflow('!input1.IsMember OR (input1.Amount != -1 && true)', 'input1.IsMember == true && input1.Amount == -1')
assert len(run([boolean])['results']) == 4
assert replay(dict(Amount=-1, IsMember=True), dict(Amount=-1), dict(Amount=0, IsMember=True)) == [['r1'], ['r0'], ['r0']]
assert run(workflow('true', 'true'), 1)['results'][0]['witness'] == {}
assert len(run(workflow('false'), 1, '--checks', 'reachability')['results']) == 1
assert run(workflow('input1.Count < 0', 'input1.Count >= 0'), model='Replay')['members'] == {'Count': 'Int32'}

# Equality with a quoted country name uses the same ordinal semantics as
# the runtime. Keep null, the empty string and unmentioned strings distinct.
country = workflow('input1.Country == "india" AND input1.Amount <= 5000',
                   'input1.Country == "india" AND input1.Amount >= 5000',
                   'input1.Country != "india" && input1.Country != null')
overlap, gap = run([country], 1)['results'][:2]
assert overlap['witness'] == dict(Country='india', Amount=5000)
assert gap['witness']['Country'] is None
assert replay(overlap['witness'], gap['witness'], dict(Country='INDIA')) == [['r0', 'r1'], [], ['r2']]
literal = workflow('input1.Country == "" or input1.Country == "other" or input1.Country == null')
other = run([literal], 1)['results'][1]['witness']
assert other['Country'] not in (None, '', 'other')
assert replay(other, dict(Country=''), dict(Country='other'), {}) == [[], ['r0'], ['r0'], ['r0']]
for expr in ['input1.Country > "A"', 'input1.Country == input1.Country', 'input1.Country == 0']:
    assert 'r0' in run(workflow(expr), 1)

groups = [boolean, dict(WorkflowName='Other', Rules=[])]
assert '--name' in run(groups, 2)
assert len(run(groups, 0, '--name', 'Discounts')['rules']) == 2
assert 'Unknown' in run(groups, 2, '--name', 'unknown')
assert 'unique' in run([boolean, boolean], 2)
for member in ['Allowed', 'Throws', 'Global', 'Optional', 'Label', 'Missing', 'count']:
    assert member in run(workflow(f'input1.{member} == true'), 1, model='Replay')
for expr in ['input1.Amount', 'input1.IsMember < true', 'input1.Amount == false', 'input2.Amount == 0',
             'input1.Amount + 1 > 0', 'input1.Amount.ToString() == "1"', 'true garbage',
             'true || input1.Unknown', 'input1.Amount < 2147483648', 'true)', '!' * 600 + 'true']:
    assert 'r0' in run(workflow(expr), 1)
for key in ['Actions', 'LocalParams', 'Rules', 'Operator', 'Exprssion']:
    rule = workflow('true')
    rule['Rules'][0][key] = []
    assert key in run(rule, 2)
assert 'GlobalParams' in run(dict(boolean, GlobalParams=[]), 2)
assert 'RuleName' in run(dict(boolean, Rules=boolean['Rules'] * 2), 2)
assert 'enabled' in run(dict(boolean, Rules=[dict(boolean['Rules'][0], Enabled=False)]), 1)
run(json.dumps(boolean).replace('"Expression":', '"Expression":"false","Expression":'), 2)
run(dict(boolean, Rules=[None]), 2)
run(dict(boolean, Rules=None), 2)
assert 'Usage' in run(sample, 2, '--checks', 'gap', text=True)
run(sample, 2, '--z3', str(policy))
# The metadata binder also recognizes a field-backed nested F# record.
policy.write_text(json.dumps(workflow('input1.Signed', '!input1.Signed')))
record = json.loads(subprocess.check_output(
    [*tool, 'rules-engine', policy, '--input', work / 'histories-records/Specs.dll',
     '--type', 'Requests/Request', '--report', 'json'], text=True))
assert record['members'] == {'Signed': 'Boolean'}
assert [r['status'] for r in record['results']] == ['proved'] * 4

invalid = subprocess.run([*tool, 'rules-engine', policy, '--input', fixture / 'Customers.dll',
                          '--type', ''], text=True, capture_output=True)
assert invalid.returncode == 2 and 'error' in invalid.stderr
# Unknown, truncated and malformed solver responses must never close a check.
solver = work / 'test-rules-solver'
# Z3 exits 1 for get-value after unsat. Only the expected missing-model
# diagnostic is benign, and only for queries that requested a witness.
for diagnostic, code in [('model is not available', 0), ('invalid command', 1)]:
    solver.write_text(f"""#!/bin/sh
echo '#0'
echo unsat
echo '(error "line 12 column 20: {diagnostic}")'
exit 1
""")
    solver.chmod(0o755)
    result = run(fixed, code, '--checks', 'overlaps', '--z3', str(solver))
    if code == 0:
        assert result['results'][0]['status'] == 'proved'
        assert isinstance(run(workflow('false'), 1, '--checks', 'reachability', '--z3', str(solver)), str)
    else:
        assert isinstance(result, str)

for response in ['#0\\nunknown', '#0\\n', '#0\\nsat\\n((v0 1000)(r0 true)(r1 true)unexpected)']:
    solver.write_text("#!/bin/sh\nprintf '" + response + "\\n'\n")
    solver.chmod(0o755)
    report = run(sample, 1, '--checks', 'overlaps', '--z3', str(solver))
    if response.endswith('unknown'):
        assert report['results'][0]['status'] == 'unresolved'
    else:
        assert isinstance(report, str)
print('ok   RulesEngine checks and witness replay against Microsoft RulesEngine')
