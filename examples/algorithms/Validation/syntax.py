"""Change only the spelling of a known guarantee. Keep both algorithms identical."""
import shutil
from evaluate import *

if __name__ == '__main__':
    mutate()
    work = Path('obj/syntax')
    (work/'obj').mkdir(parents=True, exist_ok=True)
    for f in ('Replay.cs','Algorithms.cs','obj/Mutant.cs','Validation.csproj'):
        shutil.copyfile(f, work/f)
    proof = Path('Proof.cs').read_text()
    for old, new in [
        ('var before = Prove.Nodes(head);\n        return Prove.SameNodes(Reverse(head), before.Reverse());',
         'var expected = Prove.Nodes(head).Reverse();\n        return Prove.SameNodes(Reverse(head), expected);'),
        ('return Prove.Mirrored(Mirror(root), before);',
         'return Prove.PermutedChildren(Mirror(root), before, nameof(Tree.Right), nameof(Tree.Left));')
    ]:
        assert proof.count(old) == 1
        proof = proof.replace(old, new)
    (work/'Proof.cs').write_text(proof)
    os.chdir(work)
    for c in configs:
        subprocess.run(['dotnet','build','-c',c,'-v','quiet','-p:UseSharedCompilation=false'],check=True)
    rows = [run((c,n)) for c in configs for n in ['Reverse','Mirror']]
    os.chdir('../..')
    save('syntax.json',rows)
