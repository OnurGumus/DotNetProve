#!/usr/bin/env bash
# Builds the tool and the spec projects in tests/ (and the examples in
# examples/), runs dotnet-prove on each and compares its report with
# <dir>.expected beside it: tests/<name>.expected, examples/<name>.expected
# (timings left out).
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
# Both examples in the README must keep proving.
for name in csharp fsharp zero reference broken broken-fsharp private-union diagnostics replay examples/bank examples/quicksort; do
    dir="$root/tests/$name"
    [ -d "$dir" ] || dir="$root/$name"
    projs=("$dir"/*.?sproj)
    [ ${#projs[@]} -eq 1 ] && [ -f "${projs[0]}" ] || { echo "$name: needs exactly one project"; exit 2; }
    proj=${projs[0]}
    out="$work/${name//\//_}"
    dotnet build "$dir" -c Release -o "$out" -v quiet -nologo > "$work/build.log" 2>&1 \
        || { cat "$work/build.log"; exit 2; }
    code=0
    # diagnostics: every spec fails, each also as file(line,col): error.
    options=(--report text)
    [ "$name" = zero ] && options+=(--widths 32,64)
    [ "$name" = diagnostics ] && options=(--report msbuild)
    [ "$name" = replay ] && options+=(--replay)
    # Neighbour discovery intentionally skips reference assemblies.
    [ "$name" = reference ] && options+=(--ref "$out/RefTypes.dll")
    dotnet "$work/tool/DotNetProve.dll" "$out/$(basename "${proj%.*}").dll" "${options[@]}" > "$out.out" 2>&1 || code=$?
    # The checkout's path as literal text, whatever characters it has.
    ROOT="$root/" perl -pe 's/ \[[0-9]+ ms\]$//; s/\Q$ENV{ROOT}\E//g' "$out.out" > "$out.txt"
    echo "exit $code" >> "$out.txt"
    if [ "$update" = "--update" ]; then
        cp "$out.txt" "$dir.expected"
        echo "updated ${dir#"$root"/}.expected"
    elif diff -u "$dir.expected" "$out.txt"; then
        echo "ok   $name"
    else
        echo "FAIL $name"
        status=1
    fi
    if [ "$name" = csharp ]; then
        # Starting with the caller alone must discover all three contracts
        # and reject the cycle, even through the uncontracted inline helper.
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only CannotAssumeCircularProof \
            --widths 32,64 --report text > "$work/cycle.txt" || { cat "$work/cycle.txt"; exit 1; }
        for width in 32 64; do
            for spec in First Second Third CannotAssumeCircularProof; do
                grep -Fq "ok   $spec (nint $width): fails, as it must:" "$work/cycle.txt" \
                    || { echo "FAIL --only $spec at width $width"; cat "$work/cycle.txt"; exit 1; }
            done
        done
        echo "ok   --only mutual recursion"
    fi
    if [ "$name" = broken ]; then
        bash "$dir/boundaries.sh" "$work"
    fi
    if [ "$name" = broken-fsharp ]; then
        # The final static values agree. Only the file initializer reveals
        # that the invariant reads a field before it has been initialized.
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only orderCheck \
            --widths 32,64 --report text > "$work/startup.txt" || code=$?
        for width in 32 64; do
            if [ "$code" -ne 1 ] ||
                ! grep -Fq "FAIL orderCheck (nint $width): relies on" "$work/startup.txt" ||
                ! grep -Fq "FAIL .cctor (nint $width): skipped: static field StartupOrder/Ticket::" "$work/startup.txt"; then
                cat "$work/startup.txt"
                exit 1
            fi
        done
        echo "ok   --only F# startup order"
    fi
    if [ "$name" = replay ]; then
        bash "$dir/worker.sh" "$work"
    fi
done
exit $status
