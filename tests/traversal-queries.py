"""Exercise public traversal queries, their domain checks and traversal diagnostics."""
import json
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
algorithms = root / 'examples/algorithms'
# Give every copy a distinct namespace and spec name. Keep each mutation
# separate so failure on one edit cannot hide an unchecked second edit.
cases = [
    ('Words', 'LetterCombinations', 'AllSpellings'),
    ('Sets', 'CombinationSum', 'AllSubsets'),
    ('WrongLetter', 'LetterCombinations', 'AllSpellings', "digit > '7'", "digit >= '7'", 'refuted'),
    ('LostBranch', 'LetterCombinations', 'AllSpellings', '4 : 3', '3 : 3', 'refuted'),
    ('LostOne', 'CombinationSum', 'AllSubsets', 'result, 1, k, n', 'result, 2, k, n', 'refuted'),
    ('ReachablePrefix', 'CombinationSum', 'AllSubsets', 'first <= sum;',
     'first <= sum && (left != 1 || first != 1);', 'proved'),
    ('BeyondNine', 'CombinationSum', 'AllSubsets', 'first <= sum;',
     'first <= sum || (first == 10 && left == 1 && sum == 9);', 'skipped'),
    ('EarlyStop', 'CombinationSum', 'AllSubsets', 'first <= sum', 'first < sum', 'refuted'),
    ('EmptyWords', 'LetterCombinations', 'AllSpellings', 'digits.Length != 0', 'digits.Length == 0', 'skipped'),
    ('SameSlot', 'LetterCombinations', 'AllSpellings', 'index + 1', 'index + 0', 'skipped'),
    ('BadBuffer', 'LetterCombinations', 'AllSpellings', 'buffer[index]', 'buffer[i]', 'skipped'),
    ('WrongKey', 'LetterCombinations', 'AllSpellings', 'digits[index]', 'digits[0]', 'skipped'),
    ('OtherDigits', 'LetterCombinations', 'AllSpellings', 'LetterCombinations(digits)', 'LetterCombinations("2")', 'skipped'),
    ('BadTarget', 'CombinationSum', 'AllSubsets', 'CombinationSum3(k, n)', 'CombinationSum3(k, k)', 'skipped'),
    ('ReusedDigit', 'CombinationSum', 'AllSubsets', 'result, d + 1', 'result, d + 0', 'skipped'),
    ('LostBudget', 'CombinationSum', 'AllSubsets', 'sum - d', 'sum - 1', 'skipped'),
    ('WrongLeaf', 'CombinationSum', 'AllSubsets', 'sum == 0', 'sum != 0', 'skipped'),
    ('AliasedRows', 'CombinationSum', 'AllSubsets', 'digits.AsSpan().ToArray()', 'digits', 'skipped'),
    ('ChainCaller', 'PairSum', 'TwinMaximum'),
    ('LeafCaller', 'LeafSimilar', 'LeafOrder'),
    ('LostMaximum', 'PairSum', 'TwinMaximum', 'Maximum(Snapshot(head));',
     'Wrong(Snapshot(head)); static int Wrong(int[] values) => 0;', 'refuted'),
    ('SharedSource', 'LeafSimilar', 'LeafOrder', 'Same(Leaves(root1), Leaves(root2));',
     'Wrong(Leaves(root1), Leaves(root2)); static bool Wrong(int[] a, int[] b) => a == b;', 'refuted'),
    ('SeparateCopies', 'LeafSimilar', 'LeafOrder', 'Same(Leaves(root1), Leaves(root2));',
     'Check(Leaves(root1), Leaves(root2)); static bool Check(int[] a, int[] b) => a != b;', 'proved'),
    ('EmptyCopies', 'LeafSimilar', 'LeafOrder', 'Same(Leaves(root1), Leaves(root2));',
     'Check(Leaves(root1), Leaves(root2)); static bool Check(int[] a, int[] b) => a != b;', 'skipped'),
    ('CopyWrite', 'LeafSimilar', 'LeafOrder', 'Same(Leaves(root1), Leaves(root2));',
     '''Check(Leaves(root1), Leaves(root2));
    static bool Check(int[] a, int[] b) { int x = b[0]; a[0] = ~x; return b[0] == x; }''', 'proved'),
    ('WrongComparator', 'LeafSimilar', 'LeafOrder', 'Same(Leaves(root1), Leaves(root2));',
     'Wrong(Leaves(root1), Leaves(root2)); static bool Wrong(int[] a, int[] b) => true;', 'refuted'),
    ('EmptyChain', 'PairSum', 'TwinMaximum', 'Maximum(Snapshot(head))', 'Maximum(Snapshot(null))', 'skipped'),
    ('LostSnapshot', 'PairSum', 'TwinMaximum', 'values.Add(p.val)', 'values.Add(0)', 'skipped'),
    ('WrongField', 'PairSum', 'TwinMaximum', '"next", "val"', '"next", "next"', 'skipped'),
    ('RepeatedRoot', 'LeafSimilar', 'LeafOrder', 'Leaves(root2)', 'Leaves(root1)', 'skipped'),
    ('RepeatedInput', 'LeafSimilar', 'LeafOrder', 'TreeWithLeaves<TreeNode>(b,', 'TreeWithLeaves<TreeNode>(a,', 'skipped'),
    ('SortOriginal', 'SuccessfulPairs', 'EveryBoundary', 'Array.Sort(sorted)', 'Array.Sort(potions)', 'skipped'),
    ('LostSort', 'SuccessfulPairs', 'EveryBoundary', 'Array.Sort(sorted);', '', 'skipped'),
    ('WrongThreshold', 'SuccessfulPairs', 'EveryBoundary', 'CountAll(spells, sorted, success', 'CountAll(spells, sorted, 1L', 'skipped'),
    ('WrongColumn', 'EraseOverlap', 'FewestRemovals', 'ranges[i][1]', 'ranges[i][0]', 'skipped'),
    ('Unpaired', 'MinimumArrows', 'MinimumShots', 'Array.Sort(ends, ranges)', 'Array.Sort(ends)', 'skipped'),
    ('TailoredCertificate', 'MinimumArrows', 'MinimumShots'),
    ('IndexInResult', 'SuccessfulPairs', 'EveryBoundary', 'Count(potions, spells[i], success)',
     'Count(potions, spells[j], success)', 'skipped'),
    ('WrongSlot', 'MinimumArrows', 'MinimumShots', 'Observation<int[]>(1)', 'Observation<int[]>(0)', 'skipped'),
    ('ReversedColumns', 'MinimumArrows', 'MinimumShots', 'Scan(starts, ends', 'Scan(ends, starts', 'skipped'),
    ('Score', 'MaxScore', 'BestSelection'),
    ('SumInstead', 'MaxScore', 'BestSelection', 'Math.Max(best, sum * threshold)', 'Math.Max(best, sum + threshold)', 'refuted'),
    ('WrongOrderKey', 'MaxScore', 'BestSelection', 'Sort(weights, values)', 'Sort(values, weights)', 'skipped'),
    ('WrongPriority', 'MaxScore', 'BestSelection', 'values[i], values[i]', 'values[i], weights[i]', 'skipped'),
    ('WrongGuard', 'MaxScore', 'BestSelection', 'top.Count == k', 'top.Count != k', 'skipped'),
    ('NoSelection', 'MaxScore', 'BestSelection', '100000, 100000', '0, 100000', 'skipped'),
    ('Hire', 'TotalCost', 'HiringTotal'),
    ('LateHire', 'TotalCost', 'HiringTotal', '=> left <= right;', '=> left < right;', 'refuted'),
    ('NoLast', 'TotalCost', 'HiringTotal', '=> lo <= hi;', '=> lo < hi;', 'refuted'),
    ('Crossed', 'TotalCost', 'HiringTotal', 'right.Enqueue(hi', 'right.Enqueue(lo', 'skipped'),
    ('WrongCost', 'TotalCost', 'HiringTotal', 'costs[right.Peek()]', 'costs[left.Peek()]', 'skipped'),
    ('WrongHires', 'TotalCost', 'HiringTotal', 'round < k', 'round < candidates', 'skipped'),
    ('Prefix', 'SearchSuggestions', 'EveryPrefix'),
    ('TopTwo', 'SearchSuggestions', 'EveryPrefix', 'left + 3', 'left + 2', 'refuted'),
    ('WrongRow', 'SearchSuggestions', 'EveryPrefix', 'row.Add(products[j])', 'row.Add(products[left])', 'skipped'),
    ('Unsorted', 'SearchSuggestions', 'EveryPrefix', 'StringComparer.Ordinal', 'StringComparer.OrdinalIgnoreCase', 'skipped'),
    ('ShortPrefix', 'SearchSuggestions', 'EveryPrefix', 'i < searchWord.Length', 'i < searchWord.Length - 1', 'skipped'),
    ('WrongLetter', 'SearchSuggestions', 'EveryPrefix', 'product[i] == word[i];', 'product[i] == word[0];', 'skipped'),
    ('Senate', 'Dota2Senate', 'WinningParty'),
    ('WrongParty', 'Dota2Senate', 'WinningParty', "'R'", "'D'", 'refuted'),
    ('LaterActor', 'Dota2Senate', 'WinningParty', 'r < d', 'r > d', 'refuted'),
    ('LostBan', 'Dota2Senate', 'WinningParty', 'radiant.Dequeue()', 'radiant.Peek()', 'skipped'),
    ('WrongRound', 'Dota2Senate', 'WinningParty', 'Math.Min(r, d)', 'Math.Max(r, d)', 'skipped'),
    ('WrongWinner', 'Dota2Senate', 'WinningParty', '"Dire"', '"Radiant"', 'skipped'),
    ('WrongLoop', 'Dota2Senate', 'WinningParty', 'dire.Count > 0', 'dire.Count > 1', 'skipped'),
    ('EmptySenate', 'Dota2Senate', 'WinningParty', 'seats, 10000', 'seats, 0', 'skipped'),
    ('Expanded', 'DecodeString', 'FullExpansion'),
    ('ReversedFrame', 'DecodeString', 'FullExpansion', 'Close(parent, text, times)', 'Close(text, parent, times)', 'refuted'),
    ('OldOffset', 'DecodeString', 'FullExpansion', 'return start + block.Length;', 'return start;', 'refuted'),
    ('Octal', 'DecodeString', 'FullExpansion', 'prefix * 10', 'prefix * 8', 'refuted'),
    ('StaleFrame', 'DecodeString', 'FullExpansion', 'frames.Pop()', 'frames.Peek()', 'skipped'),
    ('PartialCopy', 'DecodeString', 'FullExpansion', 'i < times', 'i < times - 1', 'skipped'),
    ('NoRoom', 'DecodeString', 'FullExpansion', '30, 300, 100000', '30, 300, 0', 'skipped'),
    ('MissingCount', 'DecodeString', 'FullExpansion', 'text, count', 'text, 1', 'skipped'),
    ('WrongReturn', 'DecodeString', 'FullExpansion', 'return text;', 'return s;', 'skipped'),
    ('Survivors', 'AsteroidCollision', 'FinalSurvivors'),
    ('IncomingSign', 'AsteroidCollision', 'FinalSurvivors', 'rock < 0', 'rock > 0', 'refuted'),
    ('Tie', 'AsteroidCollision', 'FinalSurvivors', 'older + incoming', 'older - incoming', 'refuted'),
    ('RemoveBottom', 'AsteroidCollision', 'FinalSurvivors', 'RemoveAt(stack.Count - 1)', 'RemoveAt(0)', 'skipped'),
    ('ZeroMagnitude', 'AsteroidCollision', 'FinalSurvivors', '10000, 1000', '10000, 0', 'skipped'),
    ('Rooms', 'KeysAndRooms', 'AllReachable'),
    ('Cities', 'Provinces', 'CountComponents'),
    ('Roads', 'ReorderRoutes', 'MinimumReversals'),
    ('Fractions', 'EvaluateDivision', 'PathRatios'),
    ('Boundary', 'NearestExit', 'ShortestExit'),
    ('Spread', 'RottingOranges', 'InfectionTime'),
    ('MissingDirection', 'NearestExit', 'ShortestExit', '(0, -1)', '(0, 1)', 'skipped'),
    ('ReverseWeight', 'EvaluateDivision', 'PathRatios', 'edge[0], den, num', 'edge[0], num, den', 'refuted'),
    ('View', 'RightSideView', 'RightmostLevels'),
    ('Peak', 'MaxLevelSum', 'PeakLevel'),
    ('Paths', 'PathSum', 'MatchingPaths'),
    ('Ancestor', 'LowestCommonAncestor', 'DeepestSharedNode'),
    ('WrongPosition', 'RightSideView', 'RightmostLevels', 'i + 1 == width', 'i + 2 == width', 'refuted'),
    ('LateTie', 'MaxLevelSum', 'PeakLevel', 'sum > best', 'sum >= best', 'refuted'),
    ('LeakedPrefix', 'PathSum', 'MatchingPaths', 'counts[prefix] - 1', 'counts[prefix] + 1', 'refuted'),
    ('LostTarget', 'LowestCommonAncestor', 'DeepestSharedNode', 'isQ ? 2', 'isQ ? 1', 'refuted'),
    ('WrongOrder', 'RightSideView', 'RightmostLevels', '"left", "right"', '"right", "left"', 'skipped'),
    ('GrowingLevel', 'MaxLevelSum', 'PeakLevel', 'i < width', 'i < queue.Count', 'skipped'),
    ('UnsafeSum', 'MaxLevelSum', 'PeakLevel', '"val", 100000)', '"val", 1000000)', 'skipped'),
    ('WrongTarget', 'PathSum', 'MatchingPaths', 'PathSum(root, target)', 'PathSum(root, 0)', 'skipped'),
    ('RepeatedChild', 'PathSum', 'MatchingPaths', 'Visit(node.right,', 'Visit(node.left,', 'skipped'),
    ('ImpossiblePair', 'LowestCommonAncestor', 'DeepestSharedNode', '100000L', '1L', 'skipped'),
    ('SameTarget', 'LowestCommonAncestor', 'DeepestSharedNode', 'root!, p!, q!', 'root!, p!, p!', 'skipped'),
    ('LostChild', 'LowestCommonAncestor', 'DeepestSharedNode', '(node.left, false)', '(node.right, false)', 'skipped'),
]

with tempfile.TemporaryDirectory() as tmp:
    folder = Path(tmp)
    shutil.copy(root / 'annotations/Prove.cs', folder)
    shutil.copy(algorithms / 'NuGet.Config', folder)
    (folder / 'Traversals.csproj').write_text("""<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net10.0</TargetFramework>
    <ImplicitUsings>enable</ImplicitUsings>
    <Nullable>enable</Nullable>
    <DefineConstants>$(DefineConstants);PROOF;CONTRACTS_FULL</DefineConstants>
  </PropertyGroup>
</Project>""")
    expected = {}
    for name, project, method, *edit in cases:
        files = ('Solution.cs', 'Proof.cs')
        text = '\0'.join((algorithms / project / file).read_text() for file in files)
        verdict = 'proved'
        if edit:
            old, new, verdict = edit
            if text.count(old) != 1:
                sys.exit(f'Expected one occurrence of {old!r} in {project}')
            text = text.replace(old, new)
        if name in ('SharedSource', 'SeparateCopies', 'EmptyCopies', 'CopyWrite'):
            # Both tree descriptions use the same array. A nonempty
            # List.ToArray call must still create its own storage.
            length = 0 if name == 'EmptyCopies' else 1
            text = text[:text.index('    static bool LeafOrder(')] + f"""    static bool LeafOrder(int[] a)
    {{
        Prove.Assume(a.Length == {length});
        return FromTrees(a, a);
    }}
}}
#endif
"""
        if name == 'TailoredCertificate':
            # Count only the first two intervals and fabricate a different
            # adjacent pair for each j. Three disjoint rows need three shots.
            start = text.index('        int end = ends[0], count = 1;')
            text = text[:start] + """        int n = starts.Length;
        int count = n > 1 && starts[1] > ends[0] ? 2 : 1;
        points[0] = ends[0];
        groups[0] = 1;
        groups[n - 1] = count;
        if (j == 1)
        {
            points[1] = count == 1 ? ends[0] : ends[1];
            groups[1] = count;
        }
        if (j > 1)
        {
            points[j - 1] = ends[j];
            points[j] = ends[j];
            groups[j - 1] = count;
            groups[j] = count;
        }
""" + text[text.index('        return count;', start):]
            verdict = 'skipped'
        # A single pair suffices to refute a constant zero consumer.
        # Keep the unmodified ChainCaller check on the full domain.
        if name == 'LostMaximum':
            text = text.replace('values.Length <= 100000', 'values.Length == 2')
        for width in (32, 64):
            expected[name, width] = verdict
        # The examples can also have independent helper specs. Run only
        # the public query in each copy, including for helper mutations.
        text = re.sub(r'\[Prove[^\]]*\](?=\s+static bool (?!' + method + r'\())', '', text)
        text = text.replace(method + '(', name + '(')
        for file, source in zip(files, text.split('\0'), strict=True):
            (folder / f'{name}{file}').write_text(f'namespace Case{name};\n{source}')
    subprocess.run(['dotnet', 'build', folder, '-c', 'Release', '-o', folder / 'out', '-v:q'], check=True)
    result = subprocess.run(['dotnet', sys.argv[1], folder / 'out/Traversals.dll', '--widths', '32,64',
                             '--report', 'json'], stdout=subprocess.PIPE, text=True)

report = json.loads(result.stdout)
for check in report['checks']:
    verdict = expected.pop((check['method'], check['width']))
    if check['method'] in ('TailoredCertificate', 'IndexInResult') and 'observation index' not in check['message']:
        sys.exit(check)
    if check['method'] == 'BeyondNine' and 'beyond digit nine' not in check['message']:
        sys.exit(check)
    if check['method'] == 'EmptyCopies' and 'possibly shared empty' not in check['message']:
        sys.exit(check)
    if check['status'] != verdict or check['expectedFailure'] or check['diagnostics']:
        sys.exit(check)
if expected or report.get('error') or result.returncode != 1:
    sys.exit(f"Missing {expected}, error {report.get('error')}, exit {result.returncode}")
print('ok   traversal query domains, induction and counterexamples at both widths')
