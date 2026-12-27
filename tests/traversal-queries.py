"""Exercise public traversal queries, their domain checks and traversal diagnostics."""
import json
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
    <DefineConstants>$(DefineConstants);PROOF</DefineConstants>
  </PropertyGroup>
</Project>""")
    expected = {}
    for name, project, method, *edit in cases:
        text = '\n'.join((algorithms / project / file).read_text() for file in ('Solution.cs', 'Proof.cs'))
        verdict = 'proved'
        if edit:
            old, new, verdict = edit
            if text.count(old) != 1:
                sys.exit(f'Expected one occurrence of {old!r} in {project}')
            text = text.replace(old, new)
        for width in (32, 64):
            expected[name, width] = verdict
        text = text.replace(method + '(', name + '(')
        (folder / f'{name}.cs').write_text(f'namespace Case{name};\n{text}')
    subprocess.run(['dotnet', 'build', folder, '-c', 'Release', '-o', folder / 'out', '-v:q'], check=True)
    result = subprocess.run(['dotnet', sys.argv[1], folder / 'out/Traversals.dll', '--widths', '32,64',
                             '--report', 'json'], stdout=subprocess.PIPE, text=True)

report = json.loads(result.stdout)
for check in report['checks']:
    verdict = expected.pop((check['method'], check['width']))
    if check['status'] != verdict or check['expectedFailure'] or check['diagnostics']:
        sys.exit(check)
if expected or report.get('error') or result.returncode != 1:
    sys.exit(f"Missing {expected}, error {report.get('error')}, exit {result.returncode}")
print('ok   traversal query domains, induction and counterexamples at both widths')
