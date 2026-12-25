#!/usr/bin/env bash
# Run from tests/run.sh with the just-built tool. No SDK feed or native compiler required.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tool=$1
work=$2
mkdir -p "$work"
cd "$work"
mkdir zero-core zero-lib zero
cp "$here/../../zero-core/"*.cs "$here/../../zero-core/"*.csproj zero-core/
cp "$here/../../zero-lib/BflatLib.csproj" zero-lib/
cp "$here/../../zero/Specs.csproj" zero/
cp "$here/Core.cs" zero-core/Frame.cs
cp "$here/Catch.cs" zero-lib/
cp "$here/Regions.cs" "$here/GraphTableLaws.cs" "$here/CopySizeLaws.cs" zero/
build() {
    dotnet build "$1" -c Release -v quiet -p:AllowUnsafeBlocks=true -p:NoWarn=8500 -o "$2" -p:DefineConstants="$3"
}
build zero clean CLEAN
python3 - <<'PY'
from pathlib import Path
assembly = Path('clean/Specs.dll')
data = assembly.read_bytes()
for name in (b'ExceptionState1', b'Try1', b'Try2', b'Try3'):
    old = b'_' + name + b'_\0'
    assert data.count(old) == 1
    data = data.replace(old, b'<' + name + b'>\0')
# The SDK reads directly through ldloca.s 0. Keep instruction offsets
# intact when removing the C# pointer conversion immediately before ldfld.
assert data.count(bytes.fromhex('12 00 e0 7b')) == 9
data = data.replace(bytes.fromhex('12 00 e0 7b'), bytes.fromhex('12 00 00 7b'))
assembly.write_bytes(data)
PY
args=(clean/Specs.dll --no-neighbours --corelib clean/System.Private.CoreLib.dll --widths 32,64)
dotnet "$tool" "${args[@]}" --ref clean/BflatLib.dll --budget 5000 | tee results
for width in 32 64; do
    for spec in ManyBranches WriteBeforeThrow TemporaryRecovery NullTemporary; do
        grep -Fq "ok   $spec (nint $width): proved" results
    done
    for spec in ProbeStep ProbeDistance TableOccupancy RehashSlots RehashPreserves PendingPush PendingProgress \
                ArrayTotal ArrayLimit ArrayCopy ObjectCopy BoxedCopy TableBytes PendingBytes; do
        grep -Fq "ok   $spec (nint $width): proved [" results
    done
    for spec in WrongProbeStep WrongByteGuard; do
        grep -Fq "ok   $spec (nint $width): fails, as it must: returns false" results
    done
    grep -Fq "ok   LostWrite (nint $width): fails, as it must: returns false" results
    grep -Fq "ok   ActivePool (nint $width): skipped, as it must: Zero pool observations require a sequential idle checkpoint" results
done
build zero-lib DISCARD_TEMPORARY DISCARD_TEMPORARY
code=0
dotnet "$tool" "${args[@]}" --ref DISCARD_TEMPORARY/BflatLib.dll --only TemporaryRecovery > results || code=$?
test "$code" = 1
for width in 32 64; do
    grep -Fq "FAIL TemporaryRecovery (nint $width): skipped: unrecognized Temporary.Run wrapper" results
done
echo "ok   rejected DISCARD_TEMPORARY at both widths"
build zero-lib THROW_DISPOSE THROW_DISPOSE
code=0
dotnet "$tool" "${args[@]}" --ref THROW_DISPOSE/BflatLib.dll --only TemporaryRecovery > results || code=$?
test "$code" = 1
for width in 32 64; do
    grep -Fq "FAIL TemporaryRecovery (nint $width): skipped: unrecognized Zero temporary cleanup" results
done
echo "ok   rejected THROW_DISPOSE at both widths"
for mutation in DISCARD_WRAPPER DISCARD_RECOVERY WRONG_STATE CLEAR_MARK; do
    build zero-lib "$mutation" "$mutation"
    code=0
    dotnet "$tool" "${args[@]}" --ref "$mutation/BflatLib.dll" --only WriteBeforeThrow > results || code=$?
    for width in 32 64; do
        if [ "$code" != 1 ] || ! grep -Fq "FAIL WriteBeforeThrow (nint $width): skipped: unrecognized Zero exception callback Catch::ProtectRegion" results; then
            cat results
            exit 1
        fi
    done
    echo "ok   rejected $mutation at both widths"
done
