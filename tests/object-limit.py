"""Check the object and array pools with the existing C# limit fixtures."""
import json
import os
import subprocess
import sys

tool, assembly = sys.argv[1:]


def check(method, *options, expected_exit):
    run = subprocess.run(['dotnet', tool, assembly, '--only', method, '--widths', '32,64',
                          '--report', 'json', *options], capture_output=True, text=True)
    assert run.returncode == expected_exit, (run.stdout, run.stderr)
    checks = [c for c in json.loads(run.stdout)['checks'] if c['method'] == method]
    assert [c['width'] for c in checks] == [32, 64], checks
    return checks


for method in ('SixthTag', 'Five'):
    for limit in (2, 4):
        for result in check(method, '--object-limit', str(limit), expected_exit=0):
            assert f'than the {limit} modelled' in result['message'], result

    # Both fixtures expect exhaustion at the default. With room for the
    # fifth new object the proof succeeds, so [ProveFails] must fail.
    for result in check(method, '--object-limit', '5', expected_exit=1):
        assert result['status'] == 'proved' and result['expectedFailure'] and not result['expectationMet'], result
    run = subprocess.run(['dotnet', tool, assembly, '--only', method, '--widths', '32,64',
                          '--report', 'msbuild', '--object-limit', '5'], text=True, capture_output=True,
                         env=dict(os.environ, DOTNETPROVE_EDITOR='1'))
    badges = [json.loads(line.removeprefix('PROVE_EDITOR ')) for line in run.stdout.splitlines()
              if line.startswith('PROVE_EDITOR ')]
    # --only also emits records for dependencies such as IntBuffer's constructor.
    badges = [row for row in badges if row['name'] == method]
    assert run.returncode == 1 and [row['width'] for row in badges] == [32, 64], run
    assert all(not row['ok'] and not row['proved'] for row in badges), badges

for args in ([], ['0'], ['-1'], ['many'], ['2147483648']):
    run = subprocess.run(['dotnet', tool, assembly, '--report', 'text', '--object-limit', *args],
                         capture_output=True, text=True)
    assert run.returncode == 2 and '--object-limit needs' in run.stderr, (run.stdout, run.stderr)

print('ok   configurable object and array limits at both widths')
