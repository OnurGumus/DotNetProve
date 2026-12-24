"""Generate two optimized builds. Each method calls only itself or framework code."""
from pathlib import Path
import json
import re
import subprocess

root = Path(__file__).resolve().parent
cases = json.loads((root/'mutations.json').read_text())
configs = ['Release', 'FaultA', 'FaultB']


def generate():
    original = (root/'Algorithms.cs').read_text()
    proof = (root/'Proof.cs').read_text()
    methods = list(re.finditer(r'^    public static \S+ (\w+)\(.*?^    }', original, re.M | re.S))
    if len(cases) != 50 or list(cases) != [m[1] for m in methods] or list(cases) != re.findall(r'static bool Check(\w+)\(', proof):
        raise ValueError('Require 50 implementations with matching specs and edits')
    (root/'obj').mkdir(exist_ok=True)
    outputs = [original, original]
    for match in reversed(methods):
        name, body = match[1], match[0]
        edits = cases[name]['edits']
        if len(edits) != 2 or any(re.search(r'\b'+other+r'\(', body) for other in cases if other != name):
            raise ValueError('Expected two independent edits for '+name)
        seen = {body}
        for i, (before, after) in enumerate(edits):
            changed = body.replace(before, after)
            if body.count(before) != 1 or changed in seen:
                raise ValueError('Ambiguous or duplicate mutation of '+name)
            seen.add(changed)
            outputs[i] = outputs[i][:match.start()] + changed + outputs[i][match.end():]
    for config, output in zip(configs[1:], outputs):
        (root/'obj'/(config+'.cs')).write_text(output)


def build():
    generate()
    for config in configs:
        subprocess.run(['dotnet', 'build', '-c', config, '--disable-build-servers', '-v', 'quiet'],
                       cwd=root, check=True)


if __name__ == '__main__':
    build()
