#!/usr/bin/env bash
set -euo pipefail
work=$1
mkdir -p "$work/backedge"
dotnet fsi --exec "$(dirname "$0")/ConstructorBranch.fsx" "$work/fsharp/Specs.dll" "$work/backedge/Specs.dll"
code=0
dotnet "$work/tool/DotNetProve.dll" "$work/backedge/Specs.dll" --only validWindow \
    --widths 32,64 --report text > "$work/backedge.txt" || code=$?
for width in 32 64; do
    if [ "$code" -ne 1 ] || ! grep -Fq "FAIL validWindow (nint $width): skipped: a contract block with a branch" "$work/backedge.txt"; then
        cat "$work/backedge.txt"
        exit 1
    fi
done
echo "ok   constructor branch into argument copies"
