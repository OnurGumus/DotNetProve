"""Check that all 75 lessons reject specific faults.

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
    ('CanPlaceFlowers', 'FitsExactly', 'count >= n', 'count > n'),
    ('CloseStrings', 'SameLettersAndFrequencies', 'word1.Length != word2.Length', 'word1.Length == word2.Length',
     'word1.Length <> word2.Length', 'word1.Length = word2.Length'),
    ('DeleteMiddle', 'RemovesExactlyMiddle', 'slow.next = slow.next!.next;', 'slow.next = null;',
     'slow.next <- slow.next.next', 'slow.next <- null'),
    ('DeleteOne', 'ExactlyOneDeletion', 'right - left;', 'right - left + 1;',
     'best <- right - left', 'best <- right - left + 1'),
    ('EatingSpeed', 'DeadlineBoundary', 'time <= h', 'time < h', 'time <= int64 h', 'time < int64 h'),
    ('EditDistance', 'CheapestEdit', '1 + Math.Min', '2 + Math.Min', '1 + min', '2 + min'),
    ('EqualPairs', 'CountsExactlyEqualPairs', 'pairs = 0', 'pairs = 1'),
    ('FindDifference', 'BothDifferences', 'i - Offset', 'i + Offset', 'i - 1000', 'i + 1000'),
    ('FindPeak', 'StrictPeak', 'nums[mid] < nums[mid + 1]', 'nums[mid] > nums[mid + 1]'),
    ('GcdOfStrings', 'Longest', 'size > 0', 'size > 1',
     'if a.Length % size', 'if size > 1 && a.Length % size'),
    ('GuessNumber', 'FindsHiddenNumber', 'guess(mid) > 0', 'guess(mid) >= 0'),
    ('HouseRobber', 'UpperBound', 'previous + nums[i]', 'best + nums[i]'),
    ('IncreasingTriplet', 'ExactlyWhenPresent', 'x <= middle', 'x < middle'),
    ('IsSubsequence', 'ExactlyWhenEmbedded', 's[matched] == t[j]', 's[matched] != t[j]',
     's[matched] = t[j]', 's[matched] <> t[j]'),
    ('KSumPairs', 'MaximumPairs', 'k - value', 'k + value'),
    ('KidsWithCandies', 'EveryChild', '>= most', '> most'),
    ('KthLargest', 'ThresholdRank', '>= k', '> k'),
    ('LargestAltitude', 'HighestPoint', 'highest = 0', 'highest = 1'),
    ('LongestOnes', 'LongestAffordable', 'zeroes > k', 'zeroes >= k'),
    ('LongestSubsequence', 'BestSubsequence', 'diagonal + 1', 'diagonal + 2'),
    ('MaxArea', 'BestContainer', 'best = 0', 'best = 1'),
    ('MaxAverage', 'BestMean', '(double)best / k', '(double)best / (k + 1)',
     'float best / float k', 'float best / float (k + 1)'),
    ('MaxVowels', 'MostVowels', 'i >= k', 'i > k'),
    ('MergeAlternately', 'Buffer', 'a[i / 2]', 'b[i / 2]', 'a[i/2]', 'b[i/2]'),
    ('MinimumFlips', 'CheapestRepair', 'a + b', 'a'),
    ('MoveZeroes', 'StableOrder', 'nums[read] = 0;', 'nums[read] = 1;', 'nums[read] <- 0', 'nums[read] <- 1'),
    ('OddEvenList', 'StablePositions', 'odd.next = firstEven;', 'odd.next = null;', 'odd.next <- firstEven', 'odd.next <- null'),
    ('PivotIndex', 'FirstPivot', 'left == right', 'left != right', 'left = right', 'left <> right'),
    ('ProductExceptSelf', 'EveryProduct', 'prefix * nums[i]', 'prefix + nums[i]'),
    ('RecentCounter', 'InclusiveWindow', '< t - 3000', '<= t - 3000'),
    ('RemoveStars', 'SurvivingPrefix', "stack[size++] = s[i]", "stack[size++] = 'a'",
     "stack[size] <- s[i]", "stack[size] <- 'a'"),
    ('ReverseList', 'ReversesNodes', 'head.next = prev;', 'head.next = null;',
     'current.next <- previous', 'current.next <- null'),
    ('ReverseVowels', 'ReversesOnlyVowels', 'letters[right] = s[left]', 'letters[right] = s[right]',
     'letters[right] <- s[left]', 'letters[right] <- s[right]'),
    ('ReverseWords', 'WordPositions', 'written - 1', 'written'),
    ('SearchBST', 'FindsOriginalNode', 'val < root.val', 'val > root.val',
     'value < node.``val``', 'value > node.``val``'),
    ('SmallestInfiniteSet', 'RestoreOne', 'missing[num - 1] = false', 'missing[num - 1] = true',
     'missing[num - 1] <- false', 'missing[num - 1] <- true'),
    ('StockFee', 'CashChoice', 'held + price - fee', 'held + price'),
    ('StockSpan', 'LongestSuffix', 'history[start - 1] <= price', 'history[start - 1] < price'),
    ('StringCompression', 'EveryRun', 'count > 1)', 'count > 2)', 'count > 1 then', 'count > 2 then'),
    ('Tilings', 'BoardRecurrence', '2L *', '1L *'),
    ('TreeRemove', 'PreservesOtherKeys', 'if (root.left == null) return root.right;', 'if (root.left == null) return null;',
     'obj.ReferenceEquals(root.left, null) then root.right', 'obj.ReferenceEquals(root.left, null) then null'),
    ('Tribonacci', 'ThreeTerms', 'a + b + c', 'a + b'),
    ('Trie', 'PrefixTree', 'node.IsWord = true;', 'node.IsWord = false;', 'node.IsWord <- true', 'node.IsWord <- false'),
    ('UniqueOccurrences', 'DistinctFrequencies', 'owner[frequency] != 0', 'owner[frequency] == 0',
     'owner[frequency] <> 0', 'owner[frequency] = 0'),
    ('UniquePaths', 'GridPaths', 'paths[k] = 1', 'paths[k] = 0', 'paths[k] <- 1', 'paths[k] <- 0'),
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


def prepare(work, edits, *, changed=True):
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
            path = here / name / ('Trie.cs' if name == 'Trie' and ext == 'cs' else f'Solution.{ext}')
            text = path.read_text()
            if text.count(before) != 1:
                raise SystemExit(f'Expected one occurrence of {before!r} in {path}')
            (project / path.name).write_text(text.replace(before, after) if changed else text)
    return folder



# These exercises check one observable answer on the host. Keep this selection
# explicit. A timeout or skip in a proof exercise must still fail the run.
# Each entry gives a C# call shared by both implementations, its result on the
# original and its result after the edit. Stateful examples also supply setup.
witnesses = {
    'CanPlaceFlowers': ('s.CanPlaceFlowers([1, 0, 0, 0, 1], 1)', 'true', 'false'),
    'CloseStrings': ('s.CloseStrings("a", "a")', 'true', 'false'),
    'EqualPairs': ('s.EqualPairs([[1]])', '1', '2'),
    'FindDifference': ('s.FindDifference([0], [1])[0][0]', '0', '2000'),
    'GcdOfStrings': ('s.GcdOfStrings("AA", "A")', '"A"', '""'),
    'GuessNumber': ('s.GuessNumber(3)', '2', '3', 'var s = new Solution { Pick = 2 };'),
    'HouseRobber': ('s.Rob([4, 7, 4])', '8', '15'),
    'KSumPairs': ('s.MaxOperations([3, 3], 6)', '1', '0'),
    'KthLargest': ('s.FindKthLargest([5, 5, 2], 2)', '5', '2'),
    'LargestAltitude': ('s.LargestAltitude([-3])', '0', '1'),
    'LongestOnes': ('s.LongestOnes([1, 0, 1], 1)', '3', '1'),
    'MaxAverage': ('s.FindMaxAverage([4], 1)', '4.0', '2.0'),
    'MergeAlternately': ('s.MergeAlternately("xy", "abcd")', '"xaybcd"', '"aabbcd"'),
    'PivotIndex': ('s.PivotIndex([1])', '0', '-1'),
    'ProductExceptSelf': ('s.ProductExceptSelf([2, 3])[1]', '2', '3'),
    'RecentCounter': ('s.Ping(3001)', '2', '1', 'var s = new RecentCounter(); s.Ping(1);'),
    'RemoveStars': ('s.RemoveStars("ab*c")', '"ac"', '"aa"'),
    'ReverseWords': ('s.ReverseWords("a b")', '"b a"', '"b a "'),
    'SmallestInfiniteSet': ('s.PopSmallest()', '1', '3',
                            'var s = new SmallestInfiniteSet(); s.PopSmallest(); s.PopSmallest(); s.AddBack(1);'),
    'StockSpan': ('s.Next(10)', '2', '1', 'var s = new StockSpanner(); s.Next(10);'),
    'StringCompression': ("s.Compress(['a', 'a'])", '2', '1'),
    'Tilings': ('s.NumTilings(3)', '5', '3'),
    'UniqueOccurrences': ('s.UniqueOccurrences([4])', 'true', 'false'),
}


def check_witnesses(work, edits):
    # Build each version once. Namespace the independent C# solutions so they
    # can share a runner, just as the F# solutions share LeetCode.fsproj.
    for changed in (False, True):
        folder = prepare(work / ('changed' if changed else 'original'), edits, changed=changed)
        runner = folder / 'Witnesses'
        runner.mkdir()
        (runner / 'Witnesses.csproj').write_text(
            '<Project Sdk="Microsoft.NET.Sdk"><ItemGroup>'
            '<ProjectReference Include="../FSharp/LeetCode.fsproj" />'
            '</ItemGroup></Project>')
        calls = []
        for name, *_ in edits:
            source = (folder / name / 'Solution.cs').read_text()
            (runner / f'{name}.cs').write_text(f'namespace Examples.{name};\n{source}')
            expr, original, faulty, *setup = witnesses[name]
            expected = faulty if changed else original
            for language, ns in [('C#', 'Examples'), ('F#', 'LeetCode')]:
                initial = setup[0] if setup else 'var s = new Solution();'
                initial = initial.replace('new ', f'new {ns}.{name}.')
                label = f'{language} {name} {"edited" if changed else "original"}'
                calls.append(f'''{{
    {initial}
    var actual = {expr};
    if (actual != {expected})
    {{
        Console.Error.WriteLine($"{label} expected '{{{expected}}}', got '{{actual}}'");
        return 1;
    }}
    Console.WriteLine($"{label} returned '{{actual}}' at runtime");
}}''')
        (runner / 'Program.cs').write_text('\n'.join(calls + ['return 0;']))
        build(runner, 'Release')
        subprocess.run(['dotnet', runner / 'bin/Release/net10.0/Witnesses.dll'], check=True, timeout=60)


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
    parser.add_argument('--only', metavar='PROJECT', help='Run the deliberate edit for one project in both languages')
    parser.add_argument('--traversals', action='store_true',
                        help='Test enumeration, frame, graph and binary64 arithmetic faults separately')
    args = parser.parse_args()
    projects = {p.parent.name for p in here.glob('*/Proof.fs')}
    if sorted(edit[0] for edit in faults) != sorted(projects) or not witnesses.keys() <= projects:
        raise SystemExit('Expected one exercise per paired project')
    edits = traversal_faults if args.traversals else faults
    if args.only:
        if args.traversals:
            parser.error('Use --only for a single lesson or --traversals for the additional checks')
        edits = [edit for edit in edits if edit[0] == args.only]
        if not edits:
            parser.error(f'Unknown lesson {args.only}')
        name, _, old, new, *fs = edits[0]
        for language, (before, after) in [('C#', (old, new)), ('F#', fs or (old, new))]:
            print(f'{name} ({language})\n- {before}\n+ {after}', flush=True)
    with tempfile.TemporaryDirectory(prefix='prove-steps-') as tmp:
        work = Path(tmp).resolve()
        if not args.traversals:
            cases = [e for e in edits if e[0] in witnesses]
            if cases:
                check_witnesses(work, cases)
            edits = [e for e in edits if e[0] not in witnesses]
            if not edits:
                raise SystemExit(0)
        build(root / 'src/DotNetProve', 'Release')
        folder = prepare(work, edits)
        build(folder / 'FSharp', 'Proof')
        for name, methods, *_ in edits:
            build(folder / name, 'Proof')
            for method in (methods,) if isinstance(methods, str) else methods:
                reason = unsupported.get(method) if args.traversals else None
                check_edit(folder / name / f'bin/Proof/net10.0/{name}.dll', method, reason)
                check_edit(folder / 'FSharp/bin/Proof/net10.0/LeetCode.dll', method, reason)
        if args.traversals:
            # A symlinked temp path can hide the F# project reference during restore.
            check_ratios(work / 'ratios')
