"""Score complete both-width outcomes. Preserve the raw verdicts for review."""
from collections import Counter
import json
from statistics import median
import sys

from prepare import cases, configs, root
sys.path.insert(0, str(root.parent/'Validation'))
from reporting import cell, outcome


def verdict(name, check):
    status = outcome(check)
    if status == 'refuted':
        # Induction failures may concern an unreachable step. For node checks
        # require a materialized input of the appropriate kind.
        group = cases[name]['group']
        prefix = {'Lists': ('chain of length ', 'chain ['), 'Trees': ('root ', 'preorder [')}.get(group)
        for problem in check['problems']:
            message = problem['message']
            if message.startswith('node induction:') or (prefix and not message.startswith(prefix)):
                return 'unconfirmed'
    return status


def assess(row):
    checks = row['checks']
    name = row['case']
    expected = 'proved' if row['config'] == 'Release' else 'refuted'
    opposite = 'refuted' if expected == 'proved' else 'proved'
    labels = []
    details = []
    # Flag even a single surprising width, including in a partial report.
    conflict = any(verdict(name, c) == opposite for c in checks)
    for width in (32, 64):
        selected = [c for c in checks if c['width'] == width]
        if len(selected) != 1:
            labels.append('missing' if not selected else 'duplicate')
            continue
        c = selected[0]
        status = verdict(name, c)
        if (c['method'] != 'Check'+name or c['assembly'] != 'Transfer' or c['expectedFailure']
                or c['diagnostics'] or c['assumptions'] or c['opaqueAssumptions']):
            status = 'inspect'
        labels.append(status)
        if status != expected:
            detail = (c.get('message') or status).splitlines()[0].split(' when ')[0]
            if status == 'unknown' and c.get('problems'):
                detail = ' / '.join(p['message'] for p in c['problems'] if p['answer'] == 'unknown') or detail
            if status == 'inspect':
                detail = str((c['method'], c['diagnostics'], c['assumptions'], c['opaqueAssumptions']))
            if detail not in details:
                details.append(detail)
    if row['error']:
        details.append(row['error'])
    if row['error'] or len(checks) != 2:
        result = 'incomplete'
    elif labels[0] != labels[1]:
        result = 'split'
    else:
        result = labels[0]
    return result, labels, ' '.join(details), conflict


def report(out):
    def read(name):
        return json.loads((out/(name+'.json')).read_text())
    if (out/'in-progress').exists():
        raise ValueError('Run still in progress or interrupted')
    env = read('environment')
    raw = read('verdicts')
    rows = {(r['case'], r['config']): r for r in raw}
    if len(rows) != len(raw) or set(rows) != {(n, c) for n in cases for c in configs}:
        raise ValueError('Incomplete or duplicate measurement set')
    scores = {key: assess(row) for key, row in rows.items()}
    conflicts = [key for key, result in scores.items() if result[3]]
    times = [r['wallMs'] for r in raw]

    def passed(n, c):
        return scores[n,c][0] == ('proved' if c == 'Release' else 'refuted')

    def section(label, names):
        good = sum(passed(n, 'Release') for n in names)
        bad = sum(passed(n, c) for n in names for c in configs[1:])
        complete = sum(all(passed(n, c) for c in configs) for n in names)
        elapsed = sum(rows[n,c]['wallMs'] for n in names for c in configs)
        return (f'| {label} | {good}/{len(names)} | {bad}/{2*len(names)} | '
                f'{complete}/{len(names)} | {elapsed/1000:.3f} |')

    lines = ['# Transfer benchmark', '',
             'A complete case requires the original proof and both mutation refutations at both widths.', '',
             '| Group | Originals proved | Mutations refuted | Complete cases | Process time (s) |',
             '| --- | ---: | ---: | ---: | ---: |']
    for group in dict.fromkeys(x['group'] for x in cases.values()):
        lines.append(section(group, [n for n in cases if cases[n]['group'] == group]))
    lines.append(section('Total', list(cases)))
    lines += ['', f'Unexpected proofs or refutations at either width occurred in {len(conflicts)} builds.',
              '', '## Outcomes by build', '',
              '| Outcome | Original | Fault A | Fault B |', '| --- | ---: | ---: | ---: |']
    counts = [Counter(scores[n,c][0] for n in cases) for c in configs]
    for label in sorted(set().union(*counts)):
        lines.append(f'| {label} | ' + ' | '.join(str(x[label]) for x in counts) + ' |')
    lines += ['', 'A split means the widths disagree. Each width counts separately below.', '',
              '| Outcome | 32-bit | 64-bit |', '| --- | ---: | ---: |']
    widths = [Counter(score[1][i] for score in scores.values()) for i in range(2)]
    for label in sorted(set().union(*widths)):
        lines.append(f'| {label} | {widths[0][label]} | {widths[1][label]} |')
    lines += ['', '## Measurements', '',
              f"Prover SHA-256 was `{env['tool']}`.", '',
              f"SDK {env['sdk']} on {env['platform']} with {env['solver'].split(' - ')[0]}.", '',
              f"Each process had a {env['budgetMs']/1000:g} s proof budget for both widths and a "
              f"{env['querySeconds']} s timeout per solver query. The outer limit was {env['wallSeconds']} s.",
              f"Median wall time was {median(times):g} ms across {len(times)} processes, including startup. "
              f"The longest took {max(times)} ms. The sum of process times was {sum(times)/1000:.3f} s. "
              "Two processes could run concurrently.", '',
              'Each cell gives the 32-bit and 64-bit outcomes, followed by wall time in milliseconds. '
              'The two mutations are listed in order in [mutations.json](mutations.json).', '',
              '| Case | Original | Fault A | Fault B |', '| --- | --- | --- | --- |']
    for n in cases:
        def show(c):
            status, labels, _, conflict = scores[n,c]
            note = ' ⚠' if conflict else ' (incomplete)' if status == 'incomplete' else ''
            return ' / '.join(labels) + note + f" · {rows[n,c]['wallMs']}"
        lines.append('| '+n+' | '+' | '.join(map(show, configs))+' |')
    lines += ['', '## Open or unexpected checks', '',
              'Matching messages are grouped. The raw JSON retains each width and solver profile.', '',
              '| Case | Builds | Reason |', '| --- | --- | --- |']
    for n in cases:
        reasons = {}
        for c in configs:
            if not passed(n, c):
                status, _, detail, _ = scores[n,c]
                reasons.setdefault(detail or status, []).append(c)
        for detail, builds in reasons.items():
            lines.append(f"| {n} | {', '.join(builds)} | {cell(detail)} |")
    runtime = {c: read(c) for c in configs}
    lines += ['', '## Runtime controls', '',
              'Counts are calls on the original. Fault columns give the first failing runtime input '
              'or an isolated stall. See [runtime inputs](README.md#runtime-inputs).', '',
              '| Case | Calls | Fault A | Fault B |', '| --- | ---: | --- | --- |']
    for n in cases:
        witnesses = [cell(runtime[c][n]['First']) for c in configs[1:]]
        lines.append(f"| {n} | {runtime['Release'][n]['Cases']} | `{witnesses[0]}` | `{witnesses[1]}` |")
    (out/'cases.md').write_text('\n'.join(lines)+'\n')
    print(section('Total', list(cases)))
    if conflicts:
        print('Inspect', conflicts)
        return 2
    return int(not all(passed(*key) for key in rows))


if __name__ == '__main__':
    sys.exit(report(root/'results'))
