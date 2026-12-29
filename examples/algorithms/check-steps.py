"""Check that selected examples reject specific faults.

Run check.py on the originals first. Each substitution touches Solution only.
C# and F# share a substitution unless the final two strings specify an F# edit.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from check import build, here, root, tool

faults = [
    ('ClimbingCost', 'LastJump', 'b = next;', 'b = next + 1;', 'b <- next', 'b <- next + 1'),
    ('SingleNumber', 'OddMultiplicityBit', 'unique ^= nums[i]', 'unique |= nums[i]',
     'unique ^^^ nums[i]', 'unique ||| nums[i]'),
    ('CountingBits', 'EveryBitCount', 'i & 1', 'i & 0', 'i &&& 1', 'i &&& 0'),
    ('DailyTemperatures', 'FirstWarmer', 't[next] <= t[day]', 't[next] < t[day]'),
    ('AsteroidCollision', 'ExposedPair', 'rock < 0', 'rock > 0'),
    ('DecodeString', ('AppendBlock', 'ExpandFrame', 'NestedBlocks', 'EveryEncoding'), 'start + block.Length', 'start'),
    ('Dota2Senate', ('LiveWindow', 'SmallSenate', 'OpeningBloc', 'TurnOrder'), 'r < d', 'r > d'),
    ('PairSum', 'TwinMaximum', '+ values[values.Length - 1 - i]', '- values[values.Length - 1 - i]'),
    ('MaxDepth', 'DepthMatchesLongestPath', 'MaxDepth(root.right)', 'MaxDepth(root.left)'),
    ('GoodNodes', 'CountMatchesPaths', 'node.left, peak', 'node.left, previous'),
    ('PathSum', 'CountPaths', 'counts[prefix]--;', 'counts[prefix]++;',
     'counts[prefix] - 1', 'counts[prefix] + 1'),
    ('LongestZigZag', 'LongestAlternatingPath', 'Extend(right)', 'Extend(left)',
     'Solution.Extend right', 'Solution.Extend left'),
    ('LowestCommonAncestor', 'FirstContainingSubtree', 'isQ ? 2', 'isQ ? 1',
     'isQ then 2', 'isQ then 1'),
    ('RightSideView', 'LastAtEachDepth',
     'if (node.left != null) queue.Enqueue(node.left);\n                if (node.right != null) queue.Enqueue(node.right);',
     'if (node.right != null) queue.Enqueue(node.right);\n                if (node.left != null) queue.Enqueue(node.left);',
     'if not (isNull node.left) then queue.Enqueue node.left\n                if not (isNull node.right) then queue.Enqueue node.right',
     'if not (isNull node.right) then queue.Enqueue node.right\n                if not (isNull node.left) then queue.Enqueue node.left'),
    ('MaxLevelSum', 'FirstHighestTotal', 'sum > best', 'sum >= best'),
    ('KeysAndRooms', 'ReachAll', 'remaining != left', 'remaining == left',
     'remaining <> left', 'remaining = left'),
    ('Provinces', 'CountComponents', 'edge == 1', 'edge == 0', 'edge = 1', 'edge = 0'),
    ('ReorderRoutes', 'CountOutwardEdges', 'next == parent ? 0', 'next == parent ? 1',
     'next = parent then 0', 'next = parent then 1'),
    ('EvaluateDivision', 'BinaryRounding', 'comparison > 0', 'comparison >= 0'),
    ('NearestExit', 'MinimumDistance', 'Visit(r, c + 1, next)', 'Visit(r, c - 1, next)',
     'visit r (c + 1) next', 'visit r (c - 1) next'),
    ('RottingOranges', 'MaximumDistance', 'layer + 1', 'layer + 2'),
    ('MaxScore', ('ThresholdRecord', 'PrefixScores', 'BestSelection'), 'sum * threshold', 'sum + threshold',
     'sum * int64 threshold', 'sum + int64 threshold'),
    ('TotalCost', ('DisjointWindows', 'HiringCost'), 'lo > hi', 'lo >= hi'),
    ('LetterCombinations', ('KeyMapping', 'EverySpelling'), "digit > '7'", "digit >= '7'"),
    ('CombinationSum', ('IndependentRow', 'EverySubset'), 'digits.AsSpan().ToArray()', 'digits'),
    ('EraseOverlap', 'FewestRemovals', 'start >= end', 'start > end',
     'start >= finish', 'start > finish'),
    ('MinimumArrows', 'MinimumShots', 'start > end', 'start >= end',
     'start > finish', 'start >= finish'),
    ('SuccessfulPairs', 'SharedInputs', ' * spell < success', ' * spell <= success',
     ' * int64 spell < success', ' * int64 spell <= success'),
    ('LeafSimilar', 'CompareTraversals', 'if (node.left != null) work.Push(node.left);', '',
     'visit node.left', 'visit node.right'),
    ('SearchSuggestions', ('FirstThree', 'PrefixResults'), 'left + 3', 'left + 2'),
]


# These edits exercise the surrounding traversal independently of the helper
# faults above. A changed driver may no longer admit the induction rule.
# Keep such diagnostics separate from actual counterexamples.
traversal_faults = [
    ('LetterCombinations', 'EverySpelling', 'int i = 0;', 'int i = 1;',
     'let mutable i = 0', 'let mutable i = 1'),
    ('CombinationSum', 'EverySubset', 'result, 1, k, n', 'result, 2, k, n'),
    ('DecodeString', 'EveryEncoding', 'frames.Push(state)', 'frames.Push(empty)'),
    ('EvaluateDivision', 'AllRatios', 'weight.Item2, weight.Item1', 'weight.Item1, weight.Item2',
     'edge[1], edge[0], den, num', 'edge[1], edge[0], num, den'),
]
unsupported = {
    'EveryEncoding': 'expected a balanced frame fold',
    'AllRatios': 'could not establish weighted graph invariant at directed product',
}


# Each edit must both break a concrete public result and prevent AllRatios
# from accepting the changed arithmetic. The rounding helper is unchanged.
scale_call = 'System.Math::ScaleB(Double,Int32)Double'
ratio_faults = [
    ('Lost significand bit', scale_call, '52 - Math.ILogB', '51 - Math.ILogB'),
    ('Incorrect exponent alignment', 'binade comparison',
     'Math.Max(0, -exponent)', 'Math.Max(0, 1 - exponent)', 'max 0 (-e)', 'max 0 (1 - e)'),
    ('Incorrect final scale', scale_call,
     '(double)significand, unit)', '(double)significand, unit + 1)',
     'else significand), unitExponent)', 'else significand), unitExponent + 1)'),
]


def prepare(work, edits=faults):
    folder = work / 'examples/algorithms'
    folder.mkdir(parents=True)
    (work / 'annotations').mkdir()
    for ext in ('cs', 'fs'):
        shutil.copy(root / f'annotations/Prove.{ext}', work / 'annotations')
    for file in ('Directory.Build.props', 'NuGet.Config'):
        shutil.copy(here / file, folder)
    (folder / 'FSharp').mkdir()
    shutil.copy(here / 'FSharp/LeetCode.fsproj', folder / 'FSharp')
    for name, _, old, new, *fs in edits:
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


def check_edit(assembly, method, reason=None):
    result = subprocess.run(['dotnet', tool, assembly, '--only', method, '--widths', '32,64',
                             '--z3', os.getenv('Z3', 'z3'), '--report', 'json'],
                            stdout=subprocess.PIPE, text=True)
    report = json.loads(result.stdout)
    checks = report['checks']
    status = 'skipped' if reason else 'refuted'
    if (result.returncode != 1 or report.get('error') or sorted(c['width'] for c in checks) != [32, 64] or
            any(c['method'] != method or c['status'] != status or c['diagnostics'] or
                (reason and reason not in c['message']) or
                c['expectedFailure'] for c in checks)):
        raise SystemExit(f'{assembly.stem} expected {status} for {method}\n{result.stdout}')
    verdict = 'rejected the unsupported implementation for' if reason else 'refuted'
    print(f'{assembly.stem} {verdict} {method} at 32 and 64 bits', flush=True)


def check_ratios(work):
    name = 'EvaluateDivision'
    for index, (witness, reason, *edit) in enumerate(ratio_faults):
        folder = prepare(work / str(index), [(name, 'AllRatios', *edit)])
        shutil.copy(here / name / 'Program.cs', folder / name)
        runtime = folder / 'FSharp/Runtime'
        runtime.mkdir()
        shutil.copy(here / 'FSharp/Runtime/Runtime.csproj', runtime)
        for project, assembly, runner, executable in [
            (folder / name, name, folder / name, name),
            (folder / 'FSharp', 'LeetCode', runtime, name + 'Tests'),
        ]:
            build(runner, 'Release', f'-p:Example={name}')
            result = subprocess.run(['dotnet', runner / f'bin/Release/net10.0/{executable}.dll'],
                                    capture_output=True, text=True)
            if result.returncode != 1 or result.stderr.strip() != witness:
                raise SystemExit(f'{assembly} expected {witness}\n{result.stdout}{result.stderr}')
            print(f'{assembly} reproduced "{witness}"', flush=True)
            build(project, 'Proof')
            check_edit(project / f'bin/Proof/net10.0/{assembly}.dll', 'AllRatios',
                       'could not establish weighted graph invariant at ' + reason)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--traversals', action='store_true',
                        help='Test enumeration, frame, graph and binary64 arithmetic faults separately')
    args = parser.parse_args()
    edits = traversal_faults if args.traversals else faults
    build(root / 'src/DotNetProve', 'Release')
    with tempfile.TemporaryDirectory(prefix='prove-steps-') as tmp:
        folder = prepare(Path(tmp), edits)
        build(folder / 'FSharp', 'Proof')
        for name, methods, *_ in edits:
            build(folder / name, 'Proof')
            for method in (methods,) if isinstance(methods, str) else methods:
                reason = unsupported.get(method) if args.traversals else None
                check_edit(folder / name / f'bin/Proof/net10.0/{name}.dll', method, reason)
                check_edit(folder / 'FSharp/bin/Proof/net10.0/LeetCode.dll', method, reason)
        if args.traversals:
            # A symlinked temp path can hide the F# project reference during restore.
            check_ratios(Path(tmp).resolve() / 'ratios')
