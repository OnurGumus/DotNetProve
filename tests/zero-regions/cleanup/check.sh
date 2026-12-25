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
        --corelib "$ref/System.Private.CoreLib.dll" --widths 32,64 "$@"
}
prove --ref "$ref/BflatLib.dll" --report json > results.json
python3 - <<'PY'
import json
from pathlib import Path

checks = json.loads(Path('results.json').read_text())['checks']
for width in [32, 64]:
    results = {c['method']: c for c in checks if c['width'] == width}
    assert results['BoundsHandler']['status'] == 'proved'
    result = results['Recovery']
    assert result['status'] == 'conditional', result
    assert {a['contract'] for a in result['assumptions'] if a['kind'] == 'nativeRuntime'} == {
        'Zero temporary cleanup contract', 'Zero scratch contract', 'Zero lock contract',
        'Zero monitor contract', 'single Zero fiber contract'}
    premises = {
        'WrongHandler': {'Zero temporary cleanup contract'},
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

# Run only the prover on this copy. The SDK rejects the captured delegate
# in source, but a verifier must also handle the corresponding IL safely.
dotnet fsi --reference:"$ref/../tools/zero-bitcode/Mono.Cecil.dll" --exec \
    "$here/Capture.fsx" "${assembly[0]}" Captured.dll
assembly=(Captured.dll)
prove --ref "$ref/BflatLib.dll" --only WrongTemporaryLock > captured
for width in 32 64; do
    grep -F "ok   WrongTemporaryLock (nint $width): skipped, as it must: cross-frame Zero resource" captured
done
