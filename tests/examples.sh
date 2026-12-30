#!/usr/bin/env bash
# Run the bundled examples from outside the repository.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
tool=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
example() { dotnet "$tool" example "$@"; }

example --list > names
test "$(sort -u names | wc -l)" -eq 75
grep -Fxq MergeAlternately names
for invalid in '../MergeAlternately' '--mistake' 'Missing'; do
    if example "$invalid" > usage 2>&1; then exit 1; else test "$?" = 2; fi
    grep -Fq 'dotnet prove example' usage
done
if example MergeAlternately --mistkae > usage 2>&1; then exit 1; else test "$?" = 2; fi

# Local files and ordinary CLI filters must not change the bundled lesson.
echo 'not a project' > MergeAlternately.csproj
echo 'leave me alone' > Solution.cs
mkdir -p parent/tmp
cat > parent/Directory.Build.targets <<'XML'
<Project>
  <Target Name="RejectAmbientBuild" BeforeTargets="CoreCompile">
    <Error Text="Lesson inherited Directory.Build.targets from the temp directory's parent" />
  </Target>
</Project>
XML
TMPDIR="$PWD/parent/tmp" PROVE_ONLY=Buffer PROVE_WIDTHS=32 example MergeAlternately > original
test "$(grep -Fc '10003 tests passed.' original)" = 2
test "$(grep -Fc 'MergeAlternately proved at 32, 64 bits — Buffer, MergedString' original)" = 2
# Both the C# and F# loops must preserve the input index when caching weights.
example EvaluateDivision > weights
test "$(grep -Fc 'EvaluateDivision proved at 32, 64 bits — AllRatios, MissingBeforeIdentity, BinaryRounding' weights)" = 2
example MergeAlternately --mistake > runtime
grep -Fxq -- '+ b[i / 2]' runtime
grep -Fxq -- '+ b[i/2]' runtime
test "$(grep -Fc "Returned 'xaybcd' at runtime" runtime)" = 2
test "$(grep -Fc "Returned 'aabbcd' at runtime" runtime)" = 2
example KidsWithCandies --mistake > proof
test "$(grep -Fc 'KidsWithCandies refuted at 32, 64 bits — EveryChild' proof)" = 2
# Require an actual counterexample from both compilers, including where
# FSharp.Core inlines Array.map or Array.init without an empty-array branch.
check_refutation() {
    example "$1" --mistake > refutation
    test "$(grep -Fc "$1 refuted at 32, 64 bits — $2" refutation)" = 2
}
check_refutation EqualPairs CountsExactlyEqualPairs
check_refutation LargestAltitude HighestPoint
check_refutation EraseOverlap FewestRemovals
check_refutation NearestExit MinimumDistance
check_refutation ReorderRoutes CountOutwardEdges
# An unavailable solver must never count as finding the intentional mistake.
if Z3="$work/no-such-z3" example KidsWithCandies --mistake > unresolved 2>&1; then exit 1; fi
grep -Fq 'z3 not found' unresolved
grep -Fxq 'leave me alone' Solution.cs

# Compile the actual runner with deliberately invalid resources. The installed
# command must never accept replacement sources or expectations from the caller.
mkdir -p fixture/data
cd fixture
cp "$root/src/DotNetProve/LessonRunner.cs" .
echo 'return LessonRunner.Run(args);' > Program.cs
cat > Fixture.csproj <<'XML'
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net10.0</TargetFramework>
    <OutputType>Exe</OutputType>
    <ImplicitUsings>enable</ImplicitUsings>
    <Nullable>enable</Nullable>
  </PropertyGroup>
  <ItemGroup>
    <Compile Remove="data/*.cs" />
    <EmbeddedResource Include="data/*" LogicalName="%(Filename)%(Extension)" />
  </ItemGroup>
</Project>
XML
examples="$root/examples/algorithms"
cp "$root"/annotations/Prove.{cs,fs} "$examples"/{Directory.Build.props,NuGet.Config} \
   "$examples/FSharp/LeetCode.fsproj" "$examples/FSharp/Runtime/Runtime.csproj" data/
for project in MergeAlternately KidsWithCandies HouseRobber; do
    for file in "$project.csproj" Program.cs Proof.{cs,fs} Solution.{cs,fs}; do
        cp "$examples/$project/$file" "data/$project.$file"
    done
done
cat > data/lessons.json <<'JSON'
{
  "MergeAlternately": {"proofs":["Buffer","MergedString"]},
  "KidsWithCandies": {"proofs":["EveryChild"], "refute":["EveryChild"],
    "csharp":{"before":">= most","after":"> most"},
    "fsharp":{"before":">= most","after":">= most\n#if PROOF\n#endif"}},
  "HouseRobber": {"proofs":["UpperBound","Attainable"],
    "csharp":{"before":"previous + nums[i]","after":"(previous + nums[i])"},
    "witness":{"call":"s.Rob([4, 7, 4])","original":"8","changed":"8L"}}
}
JSON
cat >> data/MergeAlternately.Solution.cs <<'CS'
#if !PROOF
class ReleaseOnly {}
#endif
CS
dotnet build Fixture.csproj -c Release -v:q
reject_lesson() {
    local message=$1
    shift
    if dotnet bin/Release/net10.0/Fixture.dll "$@" > rejected 2>&1; then exit 1; fi
    grep -Fq "$message" rejected || { cat rejected; exit 1; }
}
reject_lesson 'conditional compilation out of the solution' MergeAlternately
reject_lesson 'conditional compilation out of the solution' KidsWithCandies --mistake
reject_lesson 'The edit left the answer unchanged' HouseRobber --mistake
echo 'ok   bundled C# and F# lessons, runtime mistakes and proof refutations'
