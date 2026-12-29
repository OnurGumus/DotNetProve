"""Check mutation witnesses for computed fields and helpers with a narrower caller."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def mutations(assembly, method, count, code=1):
    result = subprocess.run(['dotnet', sys.argv[1], assembly, '--only', method, '--mutate',
                             '--widths', '32,64', '--jobs', '2', '--report', 'json'],
                            text=True, stdout=subprocess.PIPE, timeout=120)
    assert result.returncode == code, result.stdout
    rows = json.loads(result.stdout)['mutations']
    assert len(rows) == 2 * count, rows
    for width in (32, 64):
        group = [r for r in rows if r['width'] == width]
        assert len(group) == count, group
        yield group


with tempfile.TemporaryDirectory() as work:
    subprocess.run(['dotnet', 'build', Path(__file__).parent, '-c', 'Release', '-v', 'quiet',
                    '--artifacts-path', Path(work) / 'obj', '-o', work], check=True)
    assembly = Path(work) / 'Specs.dll'
    for method in ('grade', 'grades'):
        for rows in mutations(assembly, method, 7):
            # The first branch already handled 5. Only changing the first
            # constant to 6 can affect the result, not the second one.
            first, second = [r for r in rows if r['change'] == '5 -> 6']
            assert first['status'] == 'survived' and second['status'] == 'equivalent', rows
            boundary, = [r for r in rows if r['change'].endswith(': >= -> >')]
            assert boundary['status'] == 'equivalent', boundary
            for row in rows:
                if row in (second, boundary):
                    assert row['counterexample'] is None, row
                    continue
                assert row['status'] == 'survived', row
                count, = [int(v.split()[2]) for v in row['counterexample'] if v.startswith('count = ')]
                if row['site'] > first['site'] and row['change'] == '5 -> 4':
                    assert count == 4, row
                if row['change'].endswith(': >= -> <='):
                    assert count != 5, row

    warning = 'Standalone original failed: makes a string longer'
    for rows in mutations(assembly, 'notTooOld', 3, code=0):
        for row in rows:
            assert row['status'] == 'killed' and warning in row['message'], row
            assert row['detectedBy'].startswith('Grades::onlyOldTimesAreRefused('), row
    for rows in mutations(assembly, 'weakGrade', 4):
        for row in rows:
            assert row['status'] == 'survived' and warning in row['message'], row
            assert row['counterexample'] and 'differs from original' in row['message'], row
    for method, reason in [('untested', 'makes a string longer'), ('broken', 'Grades::wrongSpec')]:
        for rows in mutations(assembly, method, 4):
            for row in rows:
                assert row['status'] == 'inconclusive', row
                assert row['message'].startswith('original failed: ' + reason), row

    # Both messages have the same length. Only their characters can differ.
    for name, status in [('computedStable', 'proved'), ('computedChanging', 'refuted')]:
        result = subprocess.run(['dotnet', sys.argv[1], assembly, '--only', name,
                                 '--widths', '32,64', '--report', 'json'],
                                text=True, stdout=subprocess.PIPE, timeout=120, check=True)
        checks = json.loads(result.stdout)['checks']
        assert sorted(r['width'] for r in checks) == [32, 64], checks
        for row in checks:
            assert row['method'] == name and row['status'] == status, row
            if status == 'refuted':
                assert row['expectedFailure'] and 'Grades::variant' in row['message'], row
