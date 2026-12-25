#!/usr/bin/env bash
# The parent script supplies its fresh SDK project and local prover.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$1
mkdir "$work/cleanup"
cd "$work/cleanup"
cp "$work/cs/"{Specs.csproj,NuGet.Config} .
cp "$here/Program.cs" .
dotnet build -c Release -v quiet
bin/Release/zero03/Specs
ref=$(dotnet msbuild -getProperty:ZeroRefDir -p:Configuration=Release)
assembly=(obj/Release/zero03/*/reflection/Specs.dll)
test "${#assembly[@]}" = 1
prove() {
    dotnet "$work/tool/DotNetProve.dll" "${assembly[0]}" --no-neighbours \
        --corelib "${corelib:-$ref/System.Private.CoreLib.dll}" --widths 32,64 "$@"
}
prove --ref "$ref/BflatLib.dll" --report json > results.json
python3 - <<'PY'
import json
from pathlib import Path

checks = json.loads(Path('results.json').read_text())['checks']
for width in [32, 64]:
    results = {c['method']: c for c in checks if c['width'] == width}
    assert results['BoundsHandler']['status'] == 'proved'
    for name in ['OriginalOnly', 'PermitReplacement', 'NestedRecovery', 'PromotionWrites', 'WrongReplacementWrite']:
        assert results[name]['status'] == 'conditional', results[name]
    for name in ['LockRecovery', 'LockTransfer', 'NestedLog', 'DictionaryLookup', 'FiberRecovery', 'FiberWrite']:
        c = results[name]
        assert c['status'] == 'conditional' and c['expectationMet'], c
        contracts = {a['contract'] for a in c['assumptions'] if a['kind'] == 'nativeRuntime'}
        if name != 'FiberWrite':
            assert 'Zero lock contract' in contracts, c
        if name.startswith('Fiber'):
            assert 'single Zero fiber contract' in contracts, c
    for name in ['WrongTransfer', 'WrongLockDepth', 'ExtraExit', 'WrongDictionaryLookup', 'WrongFiberCount']:
        c = results[name]
        assert c['status'] == 'refuted' and c['expectationMet'], c
    assert 'key = 42' in results['WrongDictionaryLookup']['message']
    assert 'exits an unheld Zero lock' in results['ExtraExit']['message']
    assert results['MultipleFibers']['status'] == 'skipped'
    for name in ['ScratchRecovery', 'ColdScratch', 'MixedRecovery', 'ScratchState', 'LocalMessage',
                 'SavedMessage', 'IdleAfterThrow', 'IdleAfterReturn', 'TemporaryIndex', 'TemporaryRecovery']:
        c = results[name]
        assert c['status'] == 'conditional' and c['expectationMet'], c
        assert c['assumptions'] and all(a['kind'] == 'nativeRuntime' for a in c['assumptions']), c
    for name in ['WrongScratchAddress', 'WrongScratchState', 'WrongMessage', 'WrongScratchPool',
                 'WrongIdleBranch', 'WrongGuardedPool', 'WrongTemporaryCatch', 'WrongTemporaryResult']:
        c = results[name]
        assert c['status'] == 'refuted' and 'returns false' in c['message'] and c['expectationMet'], c
    assert 'run = false' in results['WrongIdleBranch']['message']
    assert results['TooLargeForScratch']['status'] == 'skipped'
    for name in ['IdleAfterThrow', 'SavedMessage', 'TemporaryIndex', 'MixedRecovery']:
        assert any(a['contract'] == 'Zero exception promotion contract' and 'enough space' in a['message']
                   for a in results[name]['assumptions']), results[name]
    assert all(a['contract'] != 'Zero exception promotion contract' for a in results['IdleAfterReturn']['assumptions'])
    result = results['Recovery']
    assert result['status'] == 'conditional', result
    assert {a['contract'] for a in result['assumptions'] if a['kind'] == 'nativeRuntime'} == {
        'Zero temporary cleanup contract', 'Zero scratch contract', 'Zero lock contract',
        'Zero monitor contract', 'single Zero fiber contract', 'live Zero exception contract', 'idle Zero pool contract',
        'Zero exception promotion contract'}
    premises = {
        'WrongHandler': {'Zero temporary cleanup contract', 'Zero exception promotion contract'},
        'WrongScratch': {'Zero scratch contract'},
        'WrongDepth': {'Zero lock contract'},
        'WrongCount': {'Zero lock contract', 'single Zero fiber contract'},
    }
    for name, expected in premises.items():
        c = results[name]
        assert c['expectationMet'] and c['status'] == 'refuted' and 'returns false' in c['message'], c
        assert {a['contract'] for a in c['assumptions'] if a['kind'] == 'nativeRuntime'} == expected, c
        assert all(contract in c['message'] for contract in expected), c
    for name in ['WrongHelper', 'WrongScratchLock', 'WrongNestedScratch']:
        c = results[name]
        assert c['expectationMet'] and c['status'] == 'skipped', c
    print(f'ok   native cleanup assumptions and counterexamples (nint {width})')
PY
reject() {
    local expected=$1 code=0
    shift
    prove --only Recovery "$@" > result || code=$?
    for width in 32 64; do
        if [ "$code" != 1 ] || ! grep -Fq "FAIL Recovery (nint $width): $expected" result; then
            cat result
            exit 1
        fi
    done
}
reject 'requires an unconditional proof' --ref "$ref/BflatLib.dll" --require-unconditional
for mutation in tracker scratch locks; do
    mkdir "$mutation"
    dotnet fsi --reference:"$ref/../tools/zero-bitcode/Mono.Cecil.dll" --exec \
        "$here/BreakHook.fsx" "$ref/BflatLib.dll" "$mutation/BflatLib.dll" "$mutation"
    reject 'skipped: missing Zero' --ref "$mutation/BflatLib.dll"
    echo "ok   rejected altered $mutation hook at both widths"
done

# These changes preserve the public API but alter a cleanup path.
for mutation in Depth Buffer Leave Empty Snapshot Dispose Promotion Return Track Tickets Locks \
    Reenter Growth Removal Unwind Transfer Scope Fiber Pool CapacityOf CapacityGetter Claim ClaimBranch Scratch; do
    case $mutation in
        Depth|Promotion) script=Cleanup; reason="missing Zero" ;;
        Locks) script=Locks; reason="missing Zero" ;;
        Buffer|Leave|Empty) script=Cleanup; reason="unrecognized Zero scratch cleanup" ;;
        Snapshot) script=Cleanup; reason="unrecognized Zero arena recovery snapshot" ;;
        Dispose|Return|Track|Tickets) script=Cleanup; reason="unrecognized Zero temporary cleanup" ;;
        Reenter|Growth|Removal|Unwind|Transfer) script=Locks; reason="unrecognized Zero lock log" ;;
        Scope) script=Locks; reason="unrecognized Zero dictionary wrapper" ;;
        Fiber) script=Locks; reason="unrecognized Zero fiber wrapper" ;;
        Pool|CapacityOf|CapacityGetter|Claim|ClaimBranch) script=Pool; reason="unrecognized Zero pool implementation" ;;
        Scratch) script=Scratch; reason="unrecognized Zero scratch wrapper" ;;
    esac
    mkdir "changed-$mutation"
    dotnet fsi --reference:"$ref/../tools/zero-bitcode/Mono.Cecil.dll" --exec \
        "$here/Change$script.fsx" "$ref/BflatLib.dll" "changed-$mutation/BflatLib.dll" "$mutation"
    reject "skipped: $reason" --ref "changed-$mutation/BflatLib.dll"
    echo "ok   rejected $mutation at both widths"
done

# The replacement exception exposes both an unhandled throw and a stale
# local expectation. Neither failure is reachable on successful promotion.
code=0
prove --ref "$ref/BflatLib.dll" --zero-promotion-oom --report json > oom.json || code=$?
test "$code" = 1
python3 - <<'PY'
import json
from pathlib import Path

checks = json.loads(Path('oom.json').read_text())['checks']
for width in [32, 64]:
    results = {c['method']: c for c in checks if c['width'] == width}
    failed = {name for name, c in results.items() if not c['expectationMet']}
    escapes = {'OriginalOnly', 'MixedRecovery', 'SavedMessage', 'WrongMessage', 'IdleAfterThrow',
               'TemporaryIndex', 'TemporaryRecovery', 'WrongTemporaryCatch'}
    assert failed == escapes | {'WrongReplacementWrite'}, failed
    for name in escapes:
        c = results[name]
        assert c['status'] == 'refuted' and 'throws System.OutOfMemoryException' in c['message'], c
        assert 'Zero exception promotion contract' in {a['contract'] for a in c['assumptions']}, c
    assert results['BoundsHandler']['status'] == 'proved'
    positive = ['Recovery', 'PermitReplacement', 'NestedRecovery', 'PromotionWrites']
    for name in positive:
        assert results[name]['status'] == 'conditional', results[name]
    for name in positive + ['OriginalOnly', 'AlwaysOutOfMemory', 'WrongReplacementWrite']:
        c = results[name]
        assert 'Zero exception promotion contract' in {
            a['contract'] for a in c['assumptions'] if a['kind'] == 'nativeRuntime'}, c
    for name in ['AlwaysOutOfMemory', 'WrongReplacementWrite']:
        c = results[name]
        assert c['status'] == 'refuted' and 'returns false' in c['message'], c
    print(f'ok   Zero promotion success and allocation failure (nint {width})')
PY
reject 'requires an unconditional proof' --ref "$ref/BflatLib.dll" --zero-promotion-oom --require-unconditional
cecil="$ref/../tools/zero-bitcode/Mono.Cecil.dll"
for mutation in CopyResult CopyFailure CopyRoot CopyBytes CopyQueue CopyField CopyLength CopyHash CopySeen \
    CopyHit CopyProbe CopyAlias CopyRehash CopyGrow CopyResize CopyPending CopyPop CopyCollections CopyFree; do
    mkdir "$mutation"
    dotnet fsi --reference:"$cecil" --exec "$here/ChangeCopy.fsx" "$ref/BflatLib.dll" "$mutation/BflatLib.dll" "$mutation"
    reject 'skipped: unrecognized Zero exception promotion' --ref "$mutation/BflatLib.dll"
    reject 'skipped: unrecognized Zero exception promotion' --ref "$mutation/BflatLib.dll" --zero-promotion-oom
    echo "ok   rejected $mutation at both widths"
done
dotnet fsi --reference:"$cecil" --exec "$here/ChangeAllocation.fsx" "$ref/System.Private.CoreLib.dll"
for mutation in ArrayLimit ArrayProduct ArrayLength TraceWords BoxPadding AllocatorSize NativeLimit ResizeLimit \
    CopyOrder CopyCount OomHook OomReserve get_HasPointers get_RequiresAlign8 get_IsParameterized \
    get_ElementTypeKind get_IsValueType get_BaseType get_Start get_GCSeriesCount GCSeriesSize GCSeriesOffset \
    GCPatternPointers GCPatternSkip; do
    corelib="$mutation/System.Private.CoreLib.dll" reject 'skipped: unrecognized Zero copy allocation' \
        --ref "$ref/BflatLib.dll" --zero-promotion-oom
    echo "ok   rejected $mutation at both widths"
done

# Run only the prover on this copy. The SDK rejects the captured delegate
# in source, but a verifier must also handle the corresponding IL safely.
dotnet fsi --reference:"$ref/../tools/zero-bitcode/Mono.Cecil.dll" --exec \
    "$here/Capture.fsx" "${assembly[0]}" Captured.dll
assembly=(Captured.dll)
prove --ref "$ref/BflatLib.dll" --only WrongTemporaryLock > captured
for width in 32 64; do
    grep -F "ok   WrongTemporaryLock (nint $width): skipped, as it must: cross-frame Zero resource" captured
done
