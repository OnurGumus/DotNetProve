#!/usr/bin/env bash
# Builds the tool and the spec projects in tests/, runs dotnet-prove on each
# and compares its report with tests/<name>.expected (timings left out).
#
# Usage:  tests/run.sh [--update]   (--update rewrites the .expected files)
# Needs:  the .NET 10 SDK (or newer) and z3 on PATH, or in $Z3.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
update=${1:-}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

dotnet build "$root/src/DotNetProve" -c Release -o "$work/tool" -v quiet -nologo > "$work/build.log" 2>&1 \
    || { cat "$work/build.log"; exit 2; }

status=0
# broken and broken-fsharp hold what must be reported: their expected
# reports have failures and exit 1.
for name in csharp fsharp broken broken-fsharp diagnostics; do
    dotnet build "$root/tests/$name" -c Release -o "$work/$name" -v quiet -nologo > "$work/build.log" 2>&1 \
        || { cat "$work/build.log"; exit 2; }
    code=0
    # diagnostics: every spec fails, each also as file(line,col): error.
    report=text
    [ "$name" = diagnostics ] && report=msbuild
    dotnet "$work/tool/DotNetProve.dll" "$work/$name/Specs.dll" --report $report > "$work/$name.out" 2>&1 || code=$?
    # The checkout's path as literal text, whatever characters it has.
    ROOT="$root/" perl -pe 's/ \[[0-9]+ ms\]$//; s/\Q$ENV{ROOT}\E//g' "$work/$name.out" > "$work/$name.txt"
    echo "exit $code" >> "$work/$name.txt"
    if [ "$update" = "--update" ]; then
        cp "$work/$name.txt" "$root/tests/$name.expected"
        echo "updated tests/$name.expected"
    elif diff -u "$root/tests/$name.expected" "$work/$name.txt"; then
        echo "ok   $name"
    else
        echo "FAIL $name"
        status=1
    fi
done
exit $status
