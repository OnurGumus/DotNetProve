"""Require a verdict at each width, including inputs at both domain boundaries."""
import json
import os
from pathlib import Path
import subprocess
import sys


def check(project, expected, widths=(32, 64), *options):
    result = subprocess.run(['dotnet', sys.argv[1], project / 'bin/Release/net10.0/Specs.dll',
                             *options, '--widths', ','.join(map(str, widths)),
                             '--report', 'json', '--z3', os.getenv('Z3', 'z3')],
                            text=True, stdout=subprocess.PIPE, timeout=120)
    report = json.loads(result.stdout)
    assert result.returncode == 1 and not report.get('error'), result.stdout
    pending = {(name, width) for name in expected for width in widths}
    for row in report['checks']:
        assert not row['diagnostics'] and not row['expectedFailure'], row
        status, message = expected[row['method']]
        assert row['status'] == status and message in row['message'], row
        pending.remove((row['method'], row['width']))
    assert not pending, pending


project = Path(__file__).parent
fsharp = project.parent / 'finite-fsharp'
for folder in (project, fsharp):
    subprocess.run(['dotnet', 'build', folder, '-c', 'Release', '-v', 'quiet'], check=True)

check(project, {
    'EveryPair': ('proved', ''),
    'LastPair': ('refuted', '("bb", 9)'),
    'EmptyWord': ('refuted', '("")'),
    'Overflow': ('refuted', '(2147483647) OverflowException'),
    'UnsignedSum': ('refuted', '(0) OverflowException'),
    'UnsignedFits': ('proved', ''),
    'UnsignedDifference': ('refuted', '(1) OverflowException'),
    'UnsignedProduct': ('refuted', '(1) OverflowException'),
    'UnsignedWrapAllowed': ('proved', ''),
    'UnsignedIntermediate': ('refuted', '(1) OverflowException'),
    'InclusiveBounds': ('proved', ''),
    'WritesInput': ('refuted', 'writes outside Prove.Modifies'),
    'WritesInLoop': ('refuted', 'writes outside loop Prove.Modifies'),
    'NegativeLength': ('refuted', '(-1) OverflowException'),
    'TargetAllocation': ('proved', ''),
    # The general interpreter does not yet model nested IList inputs.
    'UnrelatedHandler': ('skipped', 'a value of type System.Collections.Generic.IList'),
    'StorageLimit': ('skipped', 'finite proof exceeds'),
    'BadIndex': ('refuted', '(2) IndexOutOfRangeException'),
    'TooLarge': ('skipped', 'finite proof exceeds'),
    'NoInputs': ('skipped', 'empty finite domain'),
    'DuplicateAlphabet': ('skipped', 'distinct characters'),
    'UnsupportedOnLastInput': ('skipped', 'unsupported finite call'),
})
check(project, {
    'TargetAllocation': ('skipped', 'finite checks require a 32-bit or 64-bit target'),
}, (16,), '--only', 'TargetAllocation')
check(fsharp, {
    'InclusiveBounds': ('proved', ''),
    'WritesInput': ('refuted', 'writes outside Prove.Modifies'),
    'WritesInLoop': ('refuted', 'writes outside loop Prove.Modifies'),
    'NegativeLength': ('refuted', '(-1) ArgumentException'),
    'UnsignedSum': ('refuted', '(0) OverflowException'),
})
print('ok   finite domains, witnesses, resource limits, target widths and proof selection')
