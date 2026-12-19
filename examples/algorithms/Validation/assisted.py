"""A separate, proof-only comparison. Keep the scored sources intact."""
import shutil
from evaluate import *

def annotate(text):
    for name, invariants, measure in [
        ('FirstDescent', ['i >= 1 && (i == 1 || i <= a.Length)',
                          'Contract.ForAll(1, i, k => a[k - 1] <= a[k])'], 'a.Length - i'),
        ('RightmostMax', ['1 <= i && i <= a.Length', '0 <= best && best < i',
                          'Contract.ForAll(0, i, k => k <= best ? a[k] <= a[best] : a[k] < a[best])'], 'a.Length - i'),
        ('LowerBound', ['0 <= lo && lo <= hi && hi <= a.Length',
                        'Contract.ForAll(0, lo, k => a[k] < key)',
                        'Contract.ForAll(hi, a.Length, k => a[k] >= key)'], 'hi - lo'),
        ('Peak', ['0 <= lo && lo <= hi && hi < a.Length',
                  'lo == 0 || a[lo] >= a[lo - 1]', 'hi == a.Length - 1 || a[hi] >= a[hi + 1]'], 'hi - lo')
    ]:
        start = text.index(' ' + name + '(')
        loc = text.index('\n', text.index('for (' if name in ('FirstDescent','RightmostMax') else 'while (', start))
        if text[loc:].startswith('\n        {'):
            loc += len('\n        {')
        else:
            end = text.index('\n',loc+1)
            text = text[:loc] + '\n        {' + text[loc:end] + '\n        }' + text[end:]
            loc += len('\n        {')
        markers = [f'Prove.Invariant({fact});' for fact in invariants] + [f'Prove.Decreases({measure});']
        text = text[:loc] + ''.join('\n            '+line for line in markers) + text[loc:]
    return 'using System.Diagnostics.Contracts;\n' + text

if __name__ == '__main__':
    mutate()
    work = Path('obj/assisted')
    (work/'obj').mkdir(parents=True, exist_ok=True)
    for f in ('Replay.cs','Proof.cs','Validation.csproj'):
        shutil.copyfile(f, work/f)
    for f in ('Algorithms.cs','obj/Mutant.cs'):
        (work/f).write_text(annotate(Path(f).read_text()))
    os.chdir(work)
    for c in configs:
        subprocess.run(['dotnet','build','-c',c,'-v','quiet','-p:UseSharedCompilation=false'],check=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        rows = list(pool.map(run, [(c,n) for c in configs for n in ['FirstDescent','RightmostMax','LowerBound','Peak']]))
    os.chdir('../..')
    save('assisted.json',rows)
