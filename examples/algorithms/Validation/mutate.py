from pathlib import Path
import json, re

def mutate():
    text = Path('Algorithms.cs').read_text()
    edits = json.loads(Path('mutations.json').read_text())
    assert set(edits) == set(re.findall(r'static bool Check(\w+)\(', Path('Proof.cs').read_text()))
    for name, (old, new) in edits.items():
        start = text.index(' ' + name + '(')
        end = text.index('\n    }', start)
        method = text[start:end]
        assert old != new and method.count(old) == 1, name
        text = text[:start] + method.replace(old, new) + text[end:]
    Path('obj').mkdir(exist_ok=True)
    Path('obj/Mutant.cs').write_text(text)

if __name__ == '__main__':
    mutate()
