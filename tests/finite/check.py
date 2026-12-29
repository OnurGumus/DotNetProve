"""Require a verdict at each width, including inputs at both domain boundaries."""
import json
import os
from pathlib import Path
import subprocess
import sys

project = Path(__file__).parent
subprocess.run(['dotnet', 'build', project, '-c', 'Release', '-v', 'quiet'], check=True)
result = subprocess.run(['dotnet', sys.argv[1], project / 'bin/Release/net10.0/Specs.dll',
                         '--widths', '32,64', '--report', 'json', '--z3', os.getenv('Z3', 'z3')],
                        text=True, stdout=subprocess.PIPE, timeout=120)
expected = {
    'EveryPair': ('proved', ''),
    'LastPair': ('refuted', '("bb", 9)'),
    'EmptyWord': ('refuted', '("")'),
    'Overflow': ('refuted', '(2147483647) OverflowException'),
    'BadIndex': ('refuted', '(2) IndexOutOfRangeException'),
    'TooLarge': ('skipped', 'finite proof exceeds'),
    'NoInputs': ('skipped', 'empty finite domain'),
    'DuplicateAlphabet': ('skipped', 'distinct characters'),
    'UnsupportedOnLastInput': ('skipped', 'unsupported finite call'),
}
report = json.loads(result.stdout)
assert result.returncode == 1 and not report.get('error'), result.stdout
pending = {(name, width) for name in expected for width in (32, 64)}
for row in report['checks']:
    status, message = expected[row['method']]
    assert row['status'] == status and message in row['message'], row
    pending.remove((row['method'], row['width']))
assert not pending, pending
print('ok   finite domains, witnesses, safety checks and resource limits at both widths')
