"""Check external workflow policies and counterexample diagrams against real IL."""
from pathlib import Path
import json
import subprocess
import sys

work = Path(sys.argv[1]).resolve()
tool = work / 'tool/DotNetProve.dll'
sample = json.loads((Path(__file__).parent / 'histories/workflow.json').read_text())
policy = work / 'workflow.json'


def run(data, code=0, fixture='histories', *extra, markdown=False):
    policy.write_text(data if isinstance(data, str) else json.dumps(data))
    proc = subprocess.run(['dotnet', tool, work / fixture / 'Specs.dll', '--workflow', policy,
                           '--widths', '32,64', '--report', 'text' if markdown else 'json', *extra],
                          text=True, capture_output=True, timeout=60)
    assert proc.returncode == code, (proc.returncode, proc.stdout, proc.stderr)
    if code == 2:
        assert not proc.stdout and 'error' in proc.stderr, proc
        return proc.stderr
    if markdown:
        return proc.stdout
    report = json.loads(proc.stdout)
    if 'views' not in report:
        assert code == 1 and report['status'] == 'unresolved' and report['reason'], report
        return report
    assert [v['width'] for v in report['views']] == [32, 64]
    assert report['target'] == data['target'] and report['initial'] == data['initial']
    for view in report['views']:
        assert [c['rule']['id'] for c in view['checks']] == [r['id'] for r in data['rules']]
        for check in view['checks']:
            assert (check['witness'] is not None) == (check['status'] == 'refuted')
            state = view['initial']
            for step in check['witness'] or []:
                assert step in view['edges'] and step['from'] == state
                state = step['to']
    return report['views']


# The same extrema constraints apply to an annotated check and a workflow graph.
extrema = dict(target='UnionOrders::mapStep', initial='Pending', rules=[
    dict(id='min', kind='unreachable', state='Shipped'),
    dict(id='max', kind='unreachable', state='Cancelled')])
for view in run(extrema, 0, 'histories-unions'):
    assert view['edges'] == [{'from': 'Pending', 'command': 'Pay', 'to': 'Paid'}], view
    assert [c['status'] for c in view['checks']] == ['proved', 'proved']

# Do not draw or prove a graph that silently assumes a software fallback.
hardware = dict(target='WorkflowExamples::Hardware', initial='Ready',
                rules=[dict(id='hardware', kind='unreachable', state='Bad')])
for width in ('32', '64'):
    unresolved = run(hardware, 1, 'histories', '--widths', width)
    assert 'IsSupported = false' in unresolved['reason'] and 'views' not in unresolved, unresolved

aliases = dict(target='WorkflowExamples/Aliases::Redeem', initial='Created',
               rules=[dict(id='orders/payment@1', kind='requires', state='Settled', command='Payment'),
                      dict(id='sign``off', kind='terminal', state='Settled')])
for view in run(aliases):
    assert view['initial'] == 'Pending' and view['states'] == ['Paid', 'Pending']
    assert view['edges'] == [{'from': 'Pending', 'command': 'Pay', 'to': 'Paid'}]
    assert [c['status'] for c in view['checks']] == ['proved', 'proved']
    assert view['checks'][0]['rule'] == aliases['rules'][0]
text = run(aliases, markdown=True)
assert '`WorkflowExamples/Aliases::Redeem`' in text and '`orders/payment@1`' in text
assert '``` sign``off ```' in text and '["Pending"]' in text and '["Created"]' not in text
for view in run(dict(aliases, rules=[dict(aliases['rules'][0], command='Cancel')]), 1):
    assert view['checks'][0]['witness'] == view['edges']

# A named payload can itself be an enum alias. Keep punctuation in Markdown,
# even when the Mermaid node or edge requires a numeric entity.
authorize = dict(target='UnionOrders::authorize', initial='Pending', rules=[
    dict(id='approved', kind='requires', state='Paid', command='Approve(Lead)'),
    dict(id='never', kind='unreachable', state='Shipped')])
for view in run(authorize, 1, 'histories-unions'):
    assert view['checks'][0]['status'] == 'proved'
    assert [s['command'] for s in view['checks'][1]['witness']] == ['Approve(Manager)', 'Manual!Review']
text = run(authorize, 1, 'histories-unions', markdown=True)
assert 'Manual#33;Review' in text and '`[Approve(Manager), Manual!Review]`' in text

unrunnable = work / 'unrunnable-workflow-solver'
unrunnable.write_text('not a solver')
for fmt in ('json', 'text'):
    policy.write_text(json.dumps(sample))
    proc = subprocess.run(['dotnet', tool, work / 'histories/Specs.dll', '--workflow', policy,
                           '--z3', unrunnable, '--report', fmt], text=True, capture_output=True, timeout=30)
    assert proc.returncode == 2 and "can't be run" in proc.stderr and 'Unhandled exception' not in proc.stderr, proc
    if fmt == 'json':
        error = json.loads(proc.stdout)
        assert not error['expectationsMet'] and error['partial'] and "can't be run" in error['error']
        assert error['status'] == 'unresolved' and 'views' not in error
    else:
        assert not proc.stdout

for view in run(sample):
    assert view['unreachable'] == ['Invalid'] and len(view['edges']) == 4
    assert [c['status'] for c in view['checks']] == ['proved'] * 3

broken = dict(sample, target='Orders::Broken')
for view in run(broken, 1):
    payment, cancel, invalid = view['checks']
    assert [step['command'] for step in payment['witness']] == ['Cancel', 'Retry', 'Ship']
    assert [step['command'] for step in cancel['witness']] == ['Cancel', 'Retry']
    assert invalid['status'] == 'proved'

text = run(broken, 1, markdown=True)
assert text.count('```mermaid') == 2 and text.count('linkStyle') == 6 and 'style s5 ' in text
assert '[Cancel, Retry, Ship]' in text and '["Invalid"]' in text
assert 'No rules requested' in run(dict(sample, rules=[]), markdown=True)
for view in run(dict(sample, initial='Shipped'), 1):
    assert view['checks'][0]['witness'] == []  # Even the empty history must satisfy the policy.
    assert view['checks'][1]['status'] == 'vacuous'
for view in run(dict(sample, rules=[dict(sample['rules'][2], state='Paid')]), 1):
    assert [s['command'] for s in view['checks'][0]['witness']] == ['Pay']

for view in run(dict(sample, target='UnionOrders::apply', rules=sample['rules'][:2]), 0, 'histories-unions'):
    assert len(view['edges']) == 4 and all(c['status'] == 'proved' for c in view['checks'])
manager = dict(id='manager', kind='requires', state='Approved', command='Approve(Manager)')
approval = dict(target='Approvals::broken', initial='Draft', rules=[manager, dict(manager, id='any', command='Approve')])
for view in run(approval, 1, 'histories-payload'):
    exact, wildcard = view['checks']
    assert [s['command'] for s in exact['witness']] == ['Submit(Invoice)', 'Approve(Clerk)']
    assert wildcard['status'] == 'proved'

for view in run(dict(target='LongCycle::Step', initial='Start', rules=[])):
    assert len(view['states']) == len(view['edges']) == 20 and '19' in view['states']

# Reuse the fixtures built by workflow-discovery.py in the preceding test.
narrow, wide = run(dict(sample, target='Orders::Wide'), 1, 'histories-mined/out')
assert narrow['checks'][0]['status'] == 'proved'
assert [s['command'] for s in wide['checks'][0]['witness']] == ['Retry']
for view in run(dict(sample, target='Orders::Alternate'), 1, 'histories-mined/out'):
    assert [s['command'] for s in view['checks'][0]['witness']] == ['42', 'Ship']
assert 'ambiguous' in run(dict(target='Lamp::Set', initial='Off', rules=[]), 2, 'overloaded-workflows/out')

for bad in [dict(sample, initial='Missing'), dict(sample, target='Orders::Missing'), dict(sample, rules=[None]), dict(sample, rules=None),
            dict(sample, rules=sample['rules'] * 2), dict(sample, rule=[]),
            '{"target":"a","target":"b","initial":"Pending","rules":[]}',
            dict(sample, rules=[dict(manager, state='Shipped', command='Missing')]),
            dict(sample, rules=[dict(manager, state='Missing')]), dict(sample, rules=[dict(manager, kind='terminal')]),
            dict(sample, rules=[dict(manager, kind='unknown')])]:
    run(bad, 2)
run(sample, 2, 'histories', '--suggest')
for method in ['Writes', 'Throws', 'Restricted']:
    assert run(dict(sample, target='Orders::' + method), 1)['status'] == 'unresolved'
assert run(sample, 1, 'histories', '--budget', '1')['status'] == 'unresolved'
assert run(dict(sample, target='Requests::apply', initial='initial'), 1, 'histories-records')['status'] == 'unresolved'
print('ok   workflow diagrams, external rules, witness paths and incomplete analysis at both widths')
