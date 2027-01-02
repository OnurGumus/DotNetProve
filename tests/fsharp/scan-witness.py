"""Resolve scanMoving's solver-chosen object IDs before comparing the snapshot."""
from pathlib import Path
import re
import sys


def resolve(line):
    if ' at ScanAndRatio::scanMoving when ' not in line:
        return line
    # The scan compares windows by value. The model may share an entry or
    # choose arbitrary distinct object slots and print them in either order.
    head, bindings = line.split(', entries[', 1)
    refs = {}
    objects = {}
    for part in re.split(r', (?=entries\[|Entry#)', 'entries[' + bindings):
        if match := re.fullmatch(r'entries\[([01])\] = (Entry#\d+)', part):
            index, ref = match.groups()
            assert index not in refs, line
            refs[index] = ref
        else:
            ref, value = part.split(' = ', 1)
            assert re.fullmatch(r'Entry#\d+', ref) and ref not in objects, line
            objects[ref] = value
    assert set(refs) == {'0', '1'} and set(refs.values()) == objects.keys(), line
    return head + ''.join(f', entries[{i}] = {objects[refs[i]]}' for i in ('0', '1'))


path = Path(sys.argv[1])
path.write_text(''.join(resolve(line) + '\n' for line in path.read_text().splitlines()))
