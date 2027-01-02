#!/usr/bin/env bash
# Run with the absolute path to the built DotNetProve.dll.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
tool=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
unset GIT_DIR GIT_INDEX_FILE GIT_WORK_TREE GIT_COMMON_DIR GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 NuGetAudit=false
git init -q -b main
git config user.name "Export test"
git config user.email "test@example.invalid"
record() { git add -A && git commit -qm "$1"; }
export_branch() { dotnet "$tool" export --base main "$@"; }
reject() {
    if export_branch --branch rejected "$@" >"$work/error.log" 2>&1; then
        echo "unexpected export success"; exit 1
    fi
    ! git show-ref --verify --quiet refs/heads/rejected || exit 1
}
cat > Demo.csproj <<'XML'
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net10.0</TargetFramework>
    <DefineConstants>DEMO</DefineConstants>
  </PropertyGroup>
</Project>
XML
cat > Existing.cs <<'CS'
using System.Diagnostics.Contracts;
class Existing
{
    static int Id(int i) { Contract.Requires(i > 0); return i; }
}
CS
record "Baseline"
git switch -qc development
cp "$root/annotations/Prove.cs" .
sed 's/>DEMO</>DEMO;CONTRACTS_FULL</' Demo.csproj > temp && mv temp Demo.csproj
cat > 'Price list.cs' <<'CS'
using System.Diagnostics.Contracts;
public static class Pricing
{
    public const string Text = "Contract.Requires(n > 0);";
    [Trusted, AssumeContract("System.Math::Abs")]
    static int Magnitude(int value)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return 0;
    }
    [ContractModel("System.Math::Abs")]
    static int LocalMagnitude(int value)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return 0;
    }
    [StatefulModel("Pricing::Reference")]
    static int Model(int key) => Prove.ModelRead("prices", key);
    [TrustedAttribute, OpaqueDeterministic]
    static string Key(string value) => value;
    [MustThrow(typeof(System.ArgumentException))]
    static void Reject() => throw new System.ArgumentException();
    [Throws(typeof(System.ArgumentException))]
    static int Reference(int n) => n / 5;
    [NoAlloc, NoEscape, NoOverflow, NoThrow, Deterministic, EquivalentTo(nameof(Reference))]
    public static int Discount(int n)
    {
        Contract.Requires(
            n >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        Prove.UseContract(nameof(LocalMagnitude));
        Prove.UseContract(nameof(Model));
        Prove.NeverCalled("Pricing::Reference");
        Prove.CalledInSequence("Pricing::Read", "Pricing::Read");
        Prove.CalledInSequence(Prove.Call<int>("Pricing::Read", n), Prove.Call("Pricing::Read", 1));
        Prove.CalledWith("Pricing::Read", n);
        Prove.AlwaysCalledWith("Pricing::Read", n);
        Prove.NeverCalledWith("Pricing::Read", 0);
        return n * 2 / 10;
    }
}
CS
cat > Buffers.cs <<'CS'
using System.Diagnostics.Contracts;
using System.Collections.Generic;
namespace Orm { [System.AttributeUsage(System.AttributeTargets.Class)] public sealed class OwnedAttribute : System.Attribute { } }
namespace Shop
{
    using Orm;
    [Owned] public sealed class Address { }
}
public sealed class Box { [Owned] public byte[] Data; }
public static class Buffers
{
    public static int First(int[] data)
    {
        Prove.Assume(Prove.LengthBetween(data, 1, 100));
        Contract.Requires(Prove.AllBetween(data, 0, 400));
        Prove.ReadOnly(data);
        return data[0];
    }
    public static int Consume([Owned] byte[] data) => data.Length;
    [return: BorrowedFrom(nameof(data))]
    public static byte[] View([Borrowed] byte[] data) => data;
    public static void Edit([BorrowedMut] byte[] data) => data[0] = 1;
    [return: Owned]
    public static byte[] Create() => new byte[4];
    [CheckOwnership]
    public static int Local() => Consume(Create());
    public static int Drain([Owned, OwnedElements] Queue<byte[]> items) => items.Count;
}
CS
record "Implement pricing"
cat > Specs.cs <<'CS'
static class Specs
{
    [Prove]
    static bool DiscountPositive(int n)
    {
        Prove.Assume(n >= 0);
        Prove.Setup(Prove.Call("Pricing::Discount", Prove.Any<int>())
            .ThrowsWhen<System.ArgumentException>(price => price < 0).Returns((int price) => price + 1));
        return Pricing.Discount(n) >= 0;
    }
    [DecisionTable]
    static void Review(bool own)
    {
        Prove.Rule("deny", own);
        Prove.Rule("approve", !own);
    }
    [StateMachine("Apply", "Pending")]
    [Invariant("ValidState")]
    static bool Order(System.DayOfWeek state) => state != System.DayOfWeek.Sunday;

    [Reachable("Apply", "Pending")]
    static bool Sunday(System.DayOfWeek state) => state == System.DayOfWeek.Sunday;

    [ConcurrentProve]
    static bool TwoWorkers()
    {
        Prove.Concurrent(() => { }, () => { });
        return true;
    }
    [NoAlloc, ProveFails("returns false")]
    static bool Negative() => false;
}
CS
record "Proof specs"
sed 's/n \* 2 \/ 10/n \/ 5/' 'Price list.cs' > temp && mv temp 'Price list.cs'
record "Avoid overflow"
sed '/return n \/ 5;/i\
        Prove.Invariant(n >= 0);
' 'Price list.cs' > temp && mv temp 'Price list.cs'
record "Add invariant"
sed 's/return i;/Contract.Ensures(Contract.Result<int>() > 0); return i + 1;/' Existing.cs > temp && mv temp Existing.cs
printf '\x00\x01\x02' > payload.bin
record "Adjust offset"
tip=$(git rev-parse HEAD)
echo "uncommitted" >> Existing.cs
git add Existing.cs
echo "unstaged" >> Existing.cs
echo "untracked" > notes
index=$(git write-tree)
objects=$(git count-objects -v)
export_branch --branch review --dry-run > preview
test "$objects" = "$(git count-objects -v)"
grep -q '3 commit(s) to export' preview
! git show-ref --verify --quiet refs/heads/review || exit 1
export_branch --branch review
test "$(git rev-parse HEAD)" = "$tip"
test "$(git write-tree)" = "$index"
grep -q 'unstaged' Existing.cs && test -f notes
test "$(git branch --show-current)" = development
test "$(git log --format=%s main..review)" = "$(printf 'Adjust offset\nAvoid overflow\nImplement pricing')"
test "$(git rev-parse review:Demo.csproj)" = "$(git rev-parse main:Demo.csproj)"
test "$(git rev-parse review:payload.bin)" = "$(git rev-parse HEAD:payload.bin)"
git show review:Existing.cs | grep -q 'Contract.Requires(i > 0); return i + 1;'
git show 'review:Price list.cs' | grep -q '"Contract.Requires(n > 0);"'
git show 'review:Price list.cs' | grep -q 'static string Key(string value) => value;'
git show review:Buffers.cs | grep -Fq 'return data[0];'
if git show review:Buffers.cs | grep -Eq 'Prove\.|Contract\.'; then exit 1; fi
# Ownership marks leave with the annotation file. An ORM's class marker stays.
git show review:Buffers.cs | grep -q '    \[Owned\] public sealed class Address { }'
git show review:Buffers.cs | grep -q 'public sealed class Box { public byte\[\] Data; }'
git show review:Buffers.cs | grep -q 'public static int Consume(byte\[\] data) => data.Length;'
git show review:Buffers.cs | grep -q 'public static int Drain(Queue<byte\[\]> items) => items.Count;'
test "$(git show review:Buffers.cs | grep -Ec 'Owned|Borrowed|CheckOwnership')" = 2
for rev in $(git rev-list main..review); do
    if git grep -E '(Prove\.|ProveAttribute|StateMachine|DecisionTable|NoAlloc|NoEscape|NoOverflow|NoThrow|MustThrow|Throws|EquivalentTo|Deterministic|Contract.Ensures|CONTRACTS_FULL)' "$rev" --; then exit 1; fi
done
export_branch --branch single --squash --message "Ship pricing" --no-verify
test "$(git rev-parse single^{tree})" = "$(git rev-parse review^{tree})"
test "$(git log -1 --format=%s single)" = "Ship pricing"
test "$(git rev-parse single^)" = "$(git rev-parse main)"
if export_branch --branch review --no-verify; then exit 1; fi
git restore --source=HEAD --staged --worktree Existing.cs
echo 'class Fail { void M() { Prove.Assume(Charge()); } }' > Fail.cs
git add Fail.cs && git commit -qm "Side effect"
reject --no-verify
grep -q "side effects" error.log
echo 'class Fail { int M() => "bad"; }' > Fail.cs
git add Fail.cs && git commit -qm "Broken build"
reject --squash
grep -q "dotnet build failed" error.log
git switch -qc edit-contract "$tip"
sed 's/Requires(i > 0)/Requires(i > 5)/' Existing.cs > temp && mv temp Existing.cs
git add Existing.cs && git commit -qm "Modify existing contract"
reject --no-verify
grep -q 'modified existing annotation' error.log
git switch -qc only-proofs main
cp "$root/annotations/Prove.cs" .
cat >> Existing.cs <<'CS'

static class LocalChecks
{
    [Prove] static bool Id(int n) => n == n;
}
CS
git add Existing.cs Prove.cs && git commit -qm "Proofs in an existing file"
export_branch --branch container --no-verify
if git show-ref --verify --quiet refs/heads/container; then exit 1; fi
git switch -qc just-annotations main
sed 's/return i;/Contract.Ensures(Contract.Result<int>() > 0); return i;/' Existing.cs > temp && mv temp Existing.cs
git add Existing.cs && git commit -qm "Proofs only"
export_branch --branch empty --no-verify
if git show-ref --verify --quiet refs/heads/empty; then exit 1; fi
# One baseline occurrence protects only one of two identical annotations.
git switch -qc repeated-annotations main
sed 's/return i;/Contract.Requires(i > 0); return i + 1;/' Existing.cs > temp && mv temp Existing.cs
git add Existing.cs && git commit -qm "Repeat a contract and change the return value"
export_branch --branch repeated --no-verify
git show main:Existing.cs | sed 's/return i;/return i + 1;/' > expected
git show repeated:Existing.cs | diff -u expected -
git switch -q just-annotations
cat > Constructor.cs <<'CS'
class C { [ProveFails] public C() { Initialize(); } }
CS
git add Constructor.cs && git commit -qm "Constructor with real work"
reject --no-verify
grep -q 'proof attribute outside a method' error.log

mkdir fsharp
cd fsharp
git init -q -b main
git config user.name "Export test"
git config user.email "test@example.invalid"
cat > Demo.fsproj <<'XML'
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net10.0</TargetFramework>
  </PropertyGroup>
  <ItemGroup>
    <Compile Include="Demo.fs" />
  </ItemGroup>
</Project>
XML
echo 'module Demo' > Demo.fs
record "Baseline"
git switch -qc feature
cp "$root/annotations/Prove.fs" .
sed '/<Compile Include="Demo.fs"/i\
    <Compile Include="Prove.fs" />
/<\/PropertyGroup>/i\
    <DefineConstants>$(DefineConstants);CONTRACTS_FULL</DefineConstants>
' Demo.fsproj > temp && mv temp Demo.fsproj
cat >> Demo.fs <<'FS'
open System.Diagnostics.Contracts

[<Trusted; AssumeContract("System.Math::Abs")>]
let magnitude (value: int) : int =
    Contract.Ensures((Contract.Result<int>() >= 0))
    0

[<ContractModel("System.Math::Abs")>]
let localMagnitude (value: int) : int =
    Contract.Ensures(Contract.Result<int>() >= 0)
    0

[<StatefulModel("Demo::reference")>]
let model (key: int) = Prove.ModelRead("prices", key)

[<TrustedAttribute; OpaqueDeterministic>]
let key (value: string) = value

[<MustThrow(typeof<System.ArgumentException>)>]
let reject () : unit = raise (System.ArgumentException())

[<Throws(typeof<System.OverflowException>)>]
let reference (n: int) = 1 + n

[<NoAlloc; NoEscape; NoOverflow; NoThrow; Deterministic; EquivalentTo(nameof reference)>]
[<Impure>]
let next (n: int) =
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() > n)
    Prove.UseContract(nameof localMagnitude)
    Prove.UseContract(nameof model)
    Prove.NeverCalled("Demo::reference")
    Prove.CalledInSequence("Demo::read", "Demo::read")
    Prove.CalledInSequence(Prove.Call("Demo::read", n), Prove.Call("Demo::read", 1))
    Prove.CalledWith("Demo::read", n)
    Prove.AlwaysCalledWith("Demo::read", n)
    Prove.NeverCalledWith("Demo::read", 0)
    n + 1

[<Prove>]
let check (n: int) =
    Prove.Assume(n < 100)
    Prove.SetupSequence(Prove.Call("Demo::read", n)
        .ThrowsWhen<System.ArgumentException>(fun id -> id < 0).Returns<int, int>(fun id -> id + 1))
    next n > n

[<DecisionTable>]
let review own =
    Prove.Rule("deny", own)
    Prove.Rule("approve", not own)

[<DecisionTable>]
let branched flag =
    if flag then (Prove.Rule("yes", true))
    else Prove.Rule("no", true)

[<StateMachine("Apply", "Pending"); Invariant("validState")>]
let order (state: System.DayOfWeek) = state <> System.DayOfWeek.Sunday

[<Reachable("Apply", "Pending")>]
let sunday (state: System.DayOfWeek) = state = System.DayOfWeek.Sunday

[<ConcurrentProve>]
let twoWorkers () =
    Prove.Concurrent(System.Action(ignore), System.Action(ignore))
    true
FS
record "Add increment"
export_branch --branch clean
test "$(git rev-parse clean:Demo.fsproj)" = "$(git rev-parse main:Demo.fsproj)"
test "$(git show clean:Demo.fs)" = "$(printf 'module Demo\n\nlet key (value: string) = value\n\nlet reject () : unit = raise (System.ArgumentException())\n\nlet reference (n: int) = 1 + n\n\nlet next (n: int) =\n    n + 1')"
test "$(git ls-tree --name-only clean | wc -l | tr -d ' ')" = 2
cat >> Demo.fs <<'FS'

let first (data: int[]) =
    Prove.Assume(Prove.LengthBetween(data, 1, 100))
    Contract.Requires(Prove.AllBetween(data, 0, 400))
    Prove.ReadOnly(data)
    data[0]

let countTo (n: int) =
    let mutable i = 0
    while i < n do
        Prove.Invariant(0 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        i <- i + 1
    i
FS
record "Add counter"
export_branch --branch counter
git show counter:Demo.fs | grep -Fq '    data[0]'
git show counter:Demo.fs | grep -q 'i <- i + 1'
if git show counter:Demo.fs | grep -Eq 'Prove|localMagnitude|ContractModel'; then exit 1; fi
cat >> Demo.fs <<'FS'

type Packet = { [<Owned>] Data: byte[] }

[<return: BorrowedFrom("data")>]
let view ([<Borrowed>] data: byte[]) = data

[<CheckOwnership>]
let consume ([<Owned>] data: byte[]) = data.Length
FS
record "Add ownership"
export_branch --branch owned
git show owned:Demo.fs | grep -q 'type Packet = { Data: byte\[\] }'
git show owned:Demo.fs | grep -q 'let view (data: byte\[\]) = data'
if git show owned:Demo.fs | grep -Eq 'Owned|Borrowed|CheckOwnership'; then exit 1; fi
cat >> Demo.fs <<'FS'

let unsafeProof (n: int) =
    Contract.Requires(charge n)
    n
FS
record "Unsafe proof"
reject --no-verify
grep -q 'side effects' "$work/error.log"
git switch -qc conditional main
cat >> Demo.fs <<'FS'
#if DEBUG
let realWork n = n + 1
#endif
[<Prove>]
let check (n: int) = n = n
FS
record "Conditional code alongside a proof"
reject --no-verify
grep -q 'conditional F# source' "$work/error.log"

# A branch that copied the previous release's annotations still exports
# cleanly, including the explicit F# compile entry. Pin the original bytes.
for version in 0.1.2 0.1.7 0.1.8; do
    git switch -qc "legacy-input-$version" main
    cp "$root"/tests/export-templates/$version/Prove.{cs,fs} .
    sed '/<Compile Include="Demo.fs"/i\
    <Compile Include="Prove.fs" />
' Demo.fsproj > temp && mv temp Demo.fsproj
    echo 'let answer = 42' >> Demo.fs
    record "Use the $version annotation templates"
    export_branch --branch "legacy-$version" --no-verify
    test "$(git ls-tree --name-only "legacy-$version")" = "$(git ls-tree --name-only main)"
    test "$(git rev-parse "legacy-$version":Demo.fsproj)" = "$(git rev-parse main:Demo.fsproj)"
    git show "legacy-$version":Demo.fs | grep -q 'let answer = 42'
done

# Matching by value alone could protect the new Release definition and
# erase the Debug one. Only the literal path points to the removed helper.
git switch -qc scoped main
mkdir -p src
cat > src/Flags.props <<'XML'
<Project>
  <PropertyGroup Condition="'$(Configuration)' == 'Debug'">
    <DefineConstants>CONTRACTS_FULL</DefineConstants>
  </PropertyGroup>
</Project>
XML
record "Scoped build constants"
git switch -qc scoped-input
cp "$root/annotations/Prove.fs" .
cat > src/Flags.props <<'XML'
<Project>
  <PropertyGroup Condition="'$(Configuration)' == 'Release'">
    <DefineConstants>CONTRACTS_FULL</DefineConstants>
  </PropertyGroup>
  <PropertyGroup Condition="'$(Configuration)' == 'Debug'">
    <DefineConstants>CONTRACTS_FULL</DefineConstants>
  </PropertyGroup>
  <ItemGroup>
    <Compile Include="..\Prove.fs" />
    <Compile Include="$(Shared)\Prove.fs" />
  </ItemGroup>
</Project>
XML
record "Add release proof settings"
dotnet "$tool" export --base scoped --branch scoped-result --no-verify
cat > "$work/expected.props" <<'XML'
<Project>
  <PropertyGroup Condition="'$(Configuration)' == 'Debug'">
    <DefineConstants>CONTRACTS_FULL</DefineConstants>
  </PropertyGroup>
  <ItemGroup>
    <Compile Include="$(Shared)\Prove.fs" />
  </ItemGroup>
</Project>
XML
git show scoped-result:src/Flags.props | diff -u "$work/expected.props" -

# Regression cases for distinguishing application code from proof annotations.
# Squash each preview to inspect just the latest fixture.
mkdir "$work/receivers"
cd "$work/receivers"
git init -q -b main
git config user.name "Export test"
git config user.email "test@example.invalid"
cat > Example.cs <<'CS'
using System.Diagnostics.Contracts;
class C { int M(int n) { Contract.Requires(n > 0); return n; } static bool Check(int n) => n > 0; }
CS
cat > Example.fs <<'FS'
module Example
open System.Diagnostics.Contracts
let f n =
    Contract.Requires(n > 0)
    n
FS
record "Baseline"
git switch -qc feature
expect_rejection() {
    git add -A
    git commit -qm "$1"
    reject --no-verify --squash
    grep -q "$1" "$work/error.log" || { cat "$work/error.log"; exit 1; }
}
sed 's/Contract.Requires(n > 0)/System.Diagnostics.Contracts.Contract.Requires(n > 1)/' Example.cs > temp && mv temp Example.cs
expect_rejection "modified existing annotation"
git show main:Example.cs > Example.cs
sed 's/Contract.Requires(n > 0)/System.Diagnostics.Contracts.Contract.Requires(n > 1)/' Example.fs > temp && mv temp Example.fs
expect_rejection "modified existing annotation"
git show main:Example.fs > Example.fs
cat >> Example.cs <<'CS'
class Client {
    Validator Prove => new Validator();
    void Validate() { Prove.Assume(true); }
}
CS
expect_rejection "also declared"
git show main:Example.cs > Example.cs
cat >> Example.fs <<'FS'
module Prove =
    let mutable calls = 0
    let Assume (_: bool) = calls <- calls + 1
let validate () =
    Prove.Assume true
    Prove.calls
FS
expect_rejection "also declared"
git show main:Example.fs > Example.fs
cat >> Example.cs <<'CS'
class Probe {
    void Validate(System.Exception error) {
        Contract.Requires(Contract.ForAll(0, 1, i => { throw error; }));
    }
}
CS
expect_rejection "side effects"
git show main:Example.cs > Example.cs
cat > Example.fs <<'FS'
module Example
#if PROOFS
[<Prove>]
let check n = n = n
#endif
let f n = n
FS
expect_rejection "conditional F# source"
git show main:Example.fs > Example.fs
sed 's/static bool Check(int/[Prove] static bool Check(System.Int32/' Example.cs > temp && mv temp Example.cs
expect_rejection "pre-existing member"
git show main:Example.cs > Example.cs
for effect in 'Prove.AllBetween(data, 0, Limit())' 'Prove.LengthBetween(data, 1, n++)'; do
    git show main:Example.cs > Example.cs
    echo "class Effect { void F(int[] data, int n) { Prove.Assume($effect); } }" >> Example.cs
    expect_rejection "side effects"
done
git show main:Example.cs > Example.cs
cat >> Example.cs <<'CS'
class Prove { public static bool AllBetween(int[] a, int lo, int hi) => true; }
class Guard { void F(int[] a) { Contract.Requires(Prove.AllBetween(a, 0, 1)); } }
CS
expect_rejection "side effects"
git show main:Example.cs > Example.cs
cat >> Example.cs <<'CS'
interface IChecks { static abstract bool AllBetween(int[] data, int lo, int hi); }
class GenericGuard {
    void Check<Prove>(int[] data) where Prove : IChecks {
        Contract.Requires(Prove.AllBetween(data, 0, 1));
    }
}
CS
expect_rejection "side effects"
git show main:Example.cs > Example.cs
cat >> Example.cs <<'CS'
interface IFrame { static abstract void ReadOnly(int[] data); }
class GenericFrame<Prove> where Prove : IFrame {
    void Check(int[] data) { Prove.ReadOnly(data); }
}
CS
expect_rejection "also declared"
for effect in 'using (resource) { return true; }' 'using var local = resource; return true;' 'lock (resource) { return true; }'; do
    git show main:Example.cs > Example.cs
    echo "class Effect { void F(System.IDisposable resource) { Prove.Assume(Contract.ForAll(0, 1, i => { $effect })); } }" >> Example.cs
    expect_rejection "side effects"
done
git show main:Example.cs > Example.cs
echo '<Project><PropertyGroup><DefineConstants>DEBUG;CONTRACTS&#95;FULL</DefineConstants></PropertyGroup></Project>' > Encoded.props
expect_rejection "entity-encoded"
echo '<Project />' > Encoded.props
for effect in 'Prove.LengthBetween(data, 1, limit())' 'Prove.AllBetween(data, 0, limit())'; do
    git show main:Example.fs > Example.fs
    cat >> Example.fs <<FS
let check (data: int[]) =
    Prove.Assume($effect)
    data[0]
FS
    expect_rejection "side effects"
done
git show main:Example.fs > Example.fs
cat >> Example.fs <<'FS'
module Prove =
    let AllBetween (data, lo, hi) = true
let check (data: int[]) =
    Contract.Requires(Prove.AllBetween(data, 0, 1))
    data[0]
FS
expect_rejection "side effects"
git show main:Example.fs > Example.fs
cat > Lookalike.fs <<'FS'
namespace System.Diagnostics.Contracts
module Prove =
    let mutable calls = 0
    let AllBetween (data: int[], lo: int, hi: int) =
        calls <- calls + 1
        true

namespace Client
open System.Diagnostics.Contracts
module Guard =
    let check (data: int[]) =
        Contract.Requires(System.Diagnostics.Contracts.Prove.AllBetween(data, 0, 1))
        data[0]
FS
expect_rejection "side effects"
git rm -q Lookalike.fs
for effect in 'not flag' 'use r = resource in flag' 'assert flag; flag' 'isNull (box { new Base() with member _.M() = () })'; do
    git show main:Example.fs > Example.fs
    cat >> Example.fs <<FS
let not x = printfn "charged"; x
let run flag (resource: System.IDisposable) =
    Prove.Assume($effect)
    flag
FS
    expect_rejection "side effects"
done
for member in 'member _.Mutate n = printfn "%d" n; true' 'static member Create n = Box(n)'; do
    git show main:Example.fs > Example.fs
    cat >> Example.fs <<FS
type Box(n: int) =
    [<ProveFails>]
    $member
FS
    expect_rejection "static Boolean proof function"
done
git show main:Example.fs > Example.fs
echo 'type Box [<ProveFails>] (n: int) = member _.N = n' >> Example.fs
expect_rejection "proof attribute on a constructor"
git show main:Example.fs > Example.fs
cat > Retained.cs <<'CS'
using System.Diagnostics.Contracts;
class Handler {
    bool Check(ContractFailedEventArgs e) {
        Contract.Requires(e != null);
        return Contract.ForAll(0, 5, i => i < 5);
    }
}
CS
cat > Retained.fs <<'FS'
module Retained
open System.Diagnostics.Contracts
type Account [<NoAlloc>] (limit: int) =
    do Contract.Requires(limit >= 0)
    do
        Contract.Requires(limit < 100)
        printfn "Keep this"
    member _.Limit = limit
    [<ContractInvariantMethod>]
    member private _.Invariant() = System.Diagnostics.Contracts.Contract.Invariant(limit >= 0)
let handle (e: ContractFailedEventArgs) = e.Message
[<ProveFails>]
let expectFailure (n: int) : bool = n < 0
FS
cat > Qualified.cs <<'CS'
class Qualified {
    int F(int i) {
        System.Diagnostics.Contracts.Contract.Requires(i > 0);
        System.Diagnostics.Contracts.Prove.ReadOnly(i);
        return i;
    }
}
CS
cat > Qualified.fs <<'FS'
module Qualified
let f n =
    System.Diagnostics.Contracts.Contract.Requires(n > 0)
    System.Diagnostics.Contracts.Prove.ReadOnly(n)
    n
FS
cat > Receipt.cs <<'CS'
public class Receipt
{
    int total;
    static int Charge(int amount) => amount;
    int Price { get { total += Charge(123); return 123; } }
    int this[int i] => Price;
    public int Checkout()
    {
        var cart = this;
        var price = cart.Price;
        Prove.CalledWith("Receipt::Charge", price);
        return total;
    }
}
CS
cp Receipt.cs "$work/safe.cs"
for getter in 'cart.Price' 'Price' 'cart[0]'; do
    sed -e '/var price =/d' -e "s/, price);/, $getter);/" "$work/safe.cs" > Receipt.cs
    expect_rejection "side effects"
done
sed -e '/var price =/d' -e 's/Prove.CalledWith("Receipt::Charge", price);/Prove.CalledInSequence(Prove.Call("Receipt::Charge", cart.Price));/' "$work/safe.cs" > Receipt.cs
expect_rejection "side effects"
sed 's/Prove.Call(/Prove.Call<int>(/' Receipt.cs > temp && mv temp Receipt.cs
expect_rejection "side effects"
sed 's/Prove.CalledWith("Receipt::Charge", price);/Prove.CalledInSequence(Prove.Call<Amount>("Receipt::Charge", price));/' "$work/safe.cs" > Receipt.cs
cat >> Receipt.cs <<'CS'
struct Amount {
    public static implicit operator Amount(int n) => throw new System.InvalidOperationException();
}
CS
expect_rejection "side effects"
cat > Checked.csproj <<'XML'
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net10.0</TargetFramework>
    <CheckForOverflowUnderflow>true</CheckForOverflowUnderflow>
  </PropertyGroup>
</Project>
XML
cat > Receipt.cs <<'CS'
class Receipt {
    static void Charge(int n) { }
    static bool Checkout(int n) {
        try {
            Prove.CalledInSequence(Prove.Call("Receipt::Charge", n + 1));
            return true;
        }
        catch (System.OverflowException) { return false; }
    }
}
CS
expect_rejection "side effects"
cp "$work/safe.cs" Receipt.cs
cat >> Example.fs <<'FS'
type Cart() =
    member _.Price = printfn "charged"; 123
let checkout (cart: Cart) =
    Prove.CalledWith("Receipt::Charge", cart.Price)
    0
FS
expect_rejection "side effects"
sed 's/Prove.CalledWith("Receipt::Charge", cart.Price)/Prove.CalledInSequence(Prove.Call("Receipt::Charge", cart.Price))/' Example.fs > temp && mv temp Example.fs
expect_rejection "side effects"
git show main:Example.fs > Example.fs
cat >> Example.fs <<'FS'
type Cart =
    static member val Total = 0 with get, set
    static member Price = Cart.Total <- Cart.Total + 1; 123
open type Cart
let checkout () =
    Prove.CalledInSequence(Prove.Call("Example::f", Price))
    Cart.Total
FS
expect_rejection "side effects"
sed '/^let checkout () =/a\
    let price = Price
s/"Example::f", Price/"Example::f", price/' Example.fs > temp && mv temp Example.fs
cat >> Example.fs <<'FS'
let pay = fun (amount: int) ->
    Prove.CalledWith("Example::f", amount)
    Prove.CalledInSequence(Prove.Call("Example::f", amount))
    amount
let send (value: int option) =
    match value with
    | Some chunk ->
        Prove.CalledWith("Example::f", chunk)
        Prove.CalledInSequence(Prove.Call("Example::f", chunk))
        chunk
    | None -> 0
FS
cp Example.fs "$work/safe.fs"
# The name bound by Some must not hide a getter in the other arm.
sed -e '/^type Cart =/a\
    static member chunk = Cart.Price
' -e 's/^    | None -> 0/    | None ->\
        Prove.CalledInSequence(Prove.Call("Example::f", chunk))\
        0/' "$work/safe.fs" > Example.fs
expect_rejection "side effects"
cp "$work/safe.fs" Example.fs
record "Preserve application references"
export_branch --branch retained --squash --no-verify
git show retained:Example.fs | grep -q 'let price = Price'
if git show retained:Example.fs | grep -q 'Prove.Call'; then exit 1; fi
git show retained:Retained.cs | grep -q '^using System.Diagnostics.Contracts;'
git show retained:Retained.fs | grep -q '^open System.Diagnostics.Contracts'
git show retained:Retained.fs | grep -q 'printfn "Keep this"'
git show retained:Retained.fs | grep -q '^type Account (limit: int)'
for file in Qualified.cs Qualified.fs; do
    git show "retained:$file" | grep -Fq 'System.Diagnostics.Contracts.Prove.ReadOnly('
done
if git grep -Eq 'Requires|Invariant|NoAlloc|expectFailure' retained -- 'Retained.*' 'Qualified.*'; then exit 1; fi
# Moving the getter to a local must preserve the charge exactly once.
mkdir "$work/runtime"
git show retained:Receipt.cs > "$work/runtime/Receipt.cs"
cd "$work/runtime"
cat > Runtime.csproj <<'XML'
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><TargetFramework>net10.0</TargetFramework><OutputType>Exe</OutputType></PropertyGroup>
</Project>
XML
echo 'return new Receipt().Checkout() == 123 ? 0 : 1;' > Program.cs
dotnet run --project Runtime.csproj
echo 'ok   export'
