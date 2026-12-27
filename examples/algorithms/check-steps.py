"""Check that 23 LeetCode examples reject specific faults.

Run check.py on the originals first. Each substitution touches Solution only.
C# and F# share a substitution unless the final two strings specify an F# edit.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from check import build, here, root, tool

faults = [
    ('AsteroidCollision', 'FinalSurvivors', 'rock < 0', 'rock > 0'),
    ('DecodeString', 'FullExpansion', 'Close(parent, text, times)', 'Close(text, parent, times)'),
    ('Dota2Senate', 'WinningParty', 'r < d', 'r > d'),
    ('PathSum', 'MatchingPaths', 'counts[prefix] - 1', 'counts[prefix] + 1'),
    ('LowestCommonAncestor', 'DeepestSharedNode', 'isQ ? 2', 'isQ ? 1',
     'isQ then 2', 'isQ then 1'),
    ('RightSideView', 'RightmostLevels', 'i + 1 == width', 'i + 2 == width',
     'i + 1 = width', 'i + 2 = width'),
    ('MaxLevelSum', 'PeakLevel', 'sum + node.', 'sum - node.'),
    ('KeysAndRooms', 'AllReachable', 'left--', 'left -= 2', 'left - 1', 'left - 2'),
    ('Provinces', 'CountComponents', 'groups++', 'groups += 2', 'groups + 1', 'groups + 2'),
    ('ReorderRoutes', 'MinimumReversals', 'edge[1], 1', 'edge[1], 0'),
    ('EvaluateDivision', 'PathRatios', 'edge[0], den, num', 'edge[0], num, den'),
    ('NearestExit', 'ShortestExit', 'd + 1', 'd + 2'),
    ('RottingOranges', 'InfectionTime', 'd + 1', 'd + 2'),
    ('MaxScore', 'BestSelection', 'sum * threshold', 'sum + threshold',
     'sum * int64 threshold', 'sum + int64 threshold'),
    ('TotalCost', 'HiringTotal', 'lo <= hi', 'lo < hi'),
    ('LetterCombinations', 'KeyMapping', "digit > '7'", "digit >= '7'"),
    ('CombinationSum', 'IndependentRow', 'digits.AsSpan().ToArray()', 'digits'),
    ('SearchSuggestions', 'EveryPrefix', 'left + 3', 'left + 2'),
]


# These changes invalidate the traversal shape. Require an explicit skip
# from the traversal reader, never a proof or a fabricated counterexample.
unsupported = [
    ('LetterCombinations', 'AllSpellings', 'index + 1', 'index + 0'),
    ('CombinationSum', 'AllSubsets', 'sum - d', 'sum - 1'),
    ('PairSum', 'TwinMaximum', 'Maximum(Snapshot(head))', 'Maximum(Snapshot(head)) + 1',
     'Maximum(Solution.Snapshot(head))', 'Maximum(Solution.Snapshot(head)) + 1'),
    ('LeafSimilar', 'LeafOrder', 'Leaves(root2)', 'Leaves(root1)'),
    ('SuccessfulPairs', 'EveryBoundary', 'Array.Sort(sorted)', 'Array.Sort(spells)',
     'Array.Sort<int>(sorted)', 'Array.Sort<int>(spells)'),
    ('EraseOverlap', 'FewestRemovals', 'ranges[i][1]', 'ranges[i][0]'),
    ('MinimumArrows', 'MinimumShots', 'Scan(starts, ends', 'Scan(ends, starts'),
    ('MaxScore', 'BestSelection', 'values[i], values[i]', 'values[i], weights[i]'),
    ('TotalCost', 'HiringTotal', 'right.Enqueue(hi', 'right.Enqueue(lo'),
    ('SearchSuggestions', 'EveryPrefix', 'row.Add(products[j])', 'row.Add(products[left])'),
    ('Dota2Senate', 'WinningParty', 'radiant.Dequeue()', 'radiant.Peek()'),
    ('DecodeString', 'FullExpansion', 'frames.Pop()', 'frames.Peek()'),
    ('AsteroidCollision', 'FinalSurvivors', 'RemoveAt(stack.Count - 1)', 'RemoveAt(0)'),
    ('PathSum', 'MatchingPaths', 'Visit(node.right,', 'Visit(node.left,'),
    ('LowestCommonAncestor', 'DeepestSharedNode', '(node.right, false)', '(node.left, false)'),
    ('RightSideView', 'RightmostLevels', 'Enqueue(node.right)', 'Enqueue(node.left)',
     'Enqueue node.right', 'Enqueue node.left'),
    ('MaxLevelSum', 'PeakLevel', 'i < width', 'i < queue.Count'),
    ('KeysAndRooms', 'AllReachable', 'work.Push(key)', 'work.Push(i)', 'work.Push key', 'work.Push i'),
    ('Provinces', 'CountComponents', 'isConnected[city][j]', 'isConnected[city][city]'),
    ('ReorderRoutes', 'MinimumReversals', '(next, city)', '(next, parent)'),
    ('EvaluateDivision', 'PathRatios', 'a * num', 'a * den'),
    ('NearestExit', 'ShortestExit', '(0, -1)', '(0, 1)'),
    ('RottingOranges', 'InfectionTime', 'grid[y][x] = 2', 'grid[y][x] = 1',
     'grid[y][x] <- 2', 'grid[y][x] <- 1'),
]

additional = [
              ('LetterCombinations', 'AllSpellings', "digit > '7'", "digit >= '7'"),
              ('CombinationSum', 'AllSubsets', 'result, 1, k, n', 'result, 2, k, n'),
              ('TotalCost', 'HiringTotal', 'left <= right', 'left < right'),
              ('Dota2Senate', 'WinningParty', "'R'", "'D'"),
              ('DecodeString', 'FullExpansion', 'start + block.Length', 'start'),
              ('AsteroidCollision', 'FinalSurvivors', 'older + incoming', 'older - incoming'),
              ('MaxLevelSum', 'PeakLevel', 'sum > best', 'sum >= best'),
              ('EvaluateDivision', 'PathRatios', 'comparison > 0', 'comparison >= 0')]


def prepare(work, cases):
    folder = work / 'examples/algorithms'
    folder.mkdir(parents=True)
    (work / 'annotations').mkdir()
    for ext in ('cs', 'fs'):
        shutil.copy(root / f'annotations/Prove.{ext}', work / 'annotations')
    for file in ('Directory.Build.props', 'NuGet.Config'):
        shutil.copy(here / file, folder)
    (folder / 'FSharp').mkdir()
    shutil.copy(here / 'FSharp/LeetCode.fsproj', folder / 'FSharp')
    for name, _, old, new, *fs in cases:
        project = folder / name
        project.mkdir()
        shutil.copy(here / name / f'{name}.csproj', project)
        for ext, (before, after) in [('cs', (old, new)), ('fs', fs or (old, new))]:
            shutil.copy(here / name / f'Proof.{ext}', project)
            path = here / name / f'Solution.{ext}'
            text = path.read_text()
            if text.count(before) != 1:
                raise SystemExit(f'Expected one occurrence of {before!r} in {path}')
            (project / path.name).write_text(text.replace(before, after))
    return folder


def require_verdict(assembly, method, expected):
    result = subprocess.run(['dotnet', tool, assembly, '--only', method, '--widths', '32,64',
                             '--z3', os.getenv('Z3', 'z3'), '--report', 'json'],
                            stdout=subprocess.PIPE, text=True)
    report = json.loads(result.stdout)
    checks = report['checks']
    if (report.get('error') or sorted(c['width'] for c in checks) != [32, 64] or
            any(c['method'] != method or c['status'] != expected or c['diagnostics'] or
                (expected == 'skipped' and 'traversal at IL_' not in c['message']) or
                c['expectedFailure'] for c in checks)):
        raise SystemExit(f'{assembly.stem} expected {expected} for {method}\n{result.stdout}')
    print(f'{assembly.stem} {expected} {method} at 32 and 64 bits', flush=True)


def check_cases(cases, expected):
    with tempfile.TemporaryDirectory(prefix='prove-steps-') as tmp:
        folder = prepare(Path(tmp), cases)
        build(folder / 'FSharp', 'Proof')
        for name, method, *_ in cases:
            build(folder / name, 'Proof')
            require_verdict(folder / name / f'bin/Proof/net10.0/{name}.dll', method, expected)
            require_verdict(folder / 'FSharp/bin/Proof/net10.0/LeetCode.dll', method, expected)


if __name__ == '__main__':
    build(root / 'src/DotNetProve', 'Release')
    check_cases(faults, 'refuted')
    check_cases(additional, 'refuted')
    check_cases(unsupported, 'skipped')
