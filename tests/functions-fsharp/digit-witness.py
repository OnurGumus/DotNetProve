"""Check the actual counterexample before comparing the solver-independent report."""
from pathlib import Path
import re
import sys


def check_digit(match):
    decimal, hexadecimal = match.groups()
    n = int(decimal)
    if not (0 <= n <= 0xFFFFFFFF and n % 10 == 7 and hexadecimal == f'{n:X}'):
        raise ValueError(f'Invalid wrongDigit witness: {match[0]}')
    return 'Interpolation::wrongDigit when n % 10 = 7'


path = Path(sys.argv[1])
pattern = r'Interpolation::wrongDigit when n = ([0-9]+) \(0x([0-9A-F]+)\)$'
report, count = re.subn(pattern, check_digit, path.read_text(), flags=re.MULTILINE)
if count != 2:
    raise ValueError(f'Expected wrongDigit witnesses at both widths, found {count}')
path.write_text(report)
