"""Render each native width independently, even after a partial CLI report."""

def outcome(check):
    if check['status'] == 'skipped' and (check.get('profile') or {}).get('budgetExpired'):
        return 'budget expired'
    # A satisfying path to the unrolling limit only demonstrates a long
    # execution. Keep a separate, concrete property failure in the same check.
    if check['status'] == 'refuted':
        problems = check.get('problems', [])
        failures = [p for p in problems if not p['message'].startswith('a loop still runs after ')]
        if problems and not failures:
            return 'unroll limit'
        if not failures or any(p['underInvariant'] or p['answer'] != 'sat' for p in failures):
            return 'unconfirmed'
    return check['status']


def cell(value):
    return ' '.join(str(value).splitlines()).replace('|', r'\|').replace('`', r'\`')


def verdict(row):
    if not row:
        return 'missing'
    checks = row['checks']
    def at(width):
        selected = [c for c in checks if c['width'] == width]
        if len(selected) > 1:
            return 'duplicate'
        return outcome(selected[0]) if selected else 'missing'
    pair = ' / '.join(at(w) for w in (32, 64))
    return pair + (' (' + cell(row['error']) + ')' if row['error'] else '')


def unresolved(rows):
    details = []
    for row in rows:
        for check in row['checks']:
            if outcome(check) in ('proved', 'refuted'):
                continue
            p = check.get('profile') or {}
            site = p.get('mostVisited')
            reason = check.get('message') or outcome(check)
            if outcome(check) == 'unroll limit':
                reason = check['problems'][0]['message'].split(' when ')[0]
            if site:
                reason = reason.rstrip(".") + f". Most visited instruction was {site['method']} {site['il']} ({site['visits']} visits)."
            fields = [row['case'], row['config'], check['width'], outcome(check), check.get('elapsedMs', '—'),
                      p.get('symbolicMs', '—'), p.get('loopInferenceMs', '—'), p.get('solverMs', '—'),
                      p.get('solverCalls', '—'), reason]
            details.append('| ' + ' | '.join(map(cell, fields)) + ' |')
    if not details:
        return []
    return ['### Unresolved checks', '', 'Times are in milliseconds. Total includes work outside the three timed phases.', '',
            '| Case | Build | Bits | Outcome | Total | Symbolic | Loop inference | Solver | Solver calls | Detail |',
            '| --- | --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | --- |', *details, '']
