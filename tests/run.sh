#!/usr/bin/env bash
# Builds the tool and the spec projects in tests/ (and the examples in
# examples/), runs dotnet-prove on each and compares its report with
# <dir>.expected beside it: tests/<name>.expected, examples/<name>.expected
# (timings left out).
#
# Usage:  tests/run.sh [--update]   (--update rewrites the .expected files)
#         tests/run.sh --self       (only the prover's own contracts)
#         tests/run.sh --usage      (full suite with runtime caller checks)
# Needs:  the .NET 10 SDK (or newer) Python 3 and z3 (scripts/fetch-z3.sh --host, PATH or $Z3).
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
mode=${1:-}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

toolBuild=(-c Release -o "$work/tool" -v quiet -nologo)
if [ "$mode" = "--usage" ]; then
    export DOTNETPROVE_USAGE_DIR="$work/callers"
    mkdir "$DOTNETPROVE_USAGE_DIR"
    toolBuild+=(--artifacts-path "$work/usage-build" -p:CheckUsage=true)
    usageResults() {
        local code=$?
        if compgen -G "$DOTNETPROVE_USAGE_DIR/*.fail" > /dev/null; then
            cat "$DOTNETPROVE_USAGE_DIR"/*.fail >&2
            code=1
        elif ! compgen -G "$DOTNETPROVE_USAGE_DIR/*.hits" > /dev/null; then
            echo "No production preconditions reached" >&2
            code=1
        else
            for policy in "$root"/src/DotNetProve.Core/*.fs; do
                grep -Fq 'Contract.Requires(' "$policy" || continue
                source=${policy##*/}
                if ! grep -Fq "$source:" "$DOTNETPROVE_USAGE_DIR"/*.hits; then
                    echo "No preconditions recorded for $source" >&2
                    code=1
                fi
            done
            echo "Reached $(cat "$DOTNETPROVE_USAGE_DIR"/*.hits | sort -u | awk 'END { print NR }') distinct production preconditions"
        fi
        rm -rf "$work"
        exit "$code"
    }
    trap usageResults EXIT
fi
dotnet build "$root/src/DotNetProve" "${toolBuild[@]}" > "$work/build.log" 2>&1 \
    || { cat "$work/build.log"; exit 2; }

# Raw solver checks and the MCP deadline test also invoke z3 directly.
if [ -z "${Z3:-}" ]; then
    for solver in "$work/tool/z3/z3" "$work/tool/z3/z3.exe"; do
        if [ -x "$solver" ]; then export Z3="$solver"; break; fi
    done
fi

check_movement() {
    local spec width
    for spec in "$@"; do
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only "$spec" --widths 32,64 \
            --timeout 10 --require-unconditional --report text > "$work/movement.txt" \
            || { cat "$work/movement.txt"; exit 1; }
        for width in 32 64; do
            grep -Fq "ok   $spec (nint $width): proved" "$work/movement.txt" \
                || { cat "$work/movement.txt"; exit 1; }
        done
    done
}

status=0
# broken, broken-fsharp and examples/expenses/failing hold what must be
# reported: their expected reports have failures and exit 1.
# Both examples in the README must keep proving.
for name in self conversions runtime-operations framework-values span-escape array-limits no-escape no-escape-fsharp csharp node-traversal fsharp fsharp/consumer startup-fsharp validation-fsharp text-results-fsharp immutability immutability-fsharp map-contracts-fsharp functions-fsharp values-fsharp fstoolkit-fsharp choice-ambiguity choice-casts hierarchy hierarchy-fsharp fsharp-purity printing zero reference broken broken-fsharp private-union erased diagnostics vacuity zero-vacuity vacuity-fsharp decisions decisions-fsharp histories histories-fsharp histories-unions histories-payload histories-records aggregates histories-data-fsharp histories-data-csharp concurrency concurrency-fsharp equivalence equivalence-fsharp determinism determinism-fsharp assumptions assumptions-fsharp inlined-contracts-fsharp opaque opaque-fsharp trusted-contracts trusted-contracts-fsharp async-setup-guards inference inference-fsharp replay examples/count examples/bank examples/quicksort examples/expenses/failing examples/expenses/fixed; do
    dir="$root/tests/$name"
    build=(-c Release -v quiet -nologo)
    if [ "$name" = self ]; then
        # The normal tool reads a second build as IL. Keep its intermediates
        # separate so subsequent tool builds never pick up contract calls.
        proj="$root/src/DotNetProve/DotNetProve.csproj"
        build+=(--artifacts-path "$work/self-build" -p:SelfProof=true)
    else
        [ -d "$dir" ] || dir="$root/$name"
        projs=("$dir"/*.?sproj)
        [ ${#projs[@]} -eq 1 ] && [ -f "${projs[0]}" ] || { echo "$name: needs exactly one project"; exit 2; }
        proj=${projs[0]}
    fi
    # Exercise the same unannotated F# loops with only the result specs.
    if [ "$name" = examples/count ]; then
        build=(-c Proof -p:DebugType=None -v quiet -nologo)
    fi
    # Match the proof server's build, including the spec's own FSharp.Core.
    [[ "$name" = immutability-fsharp || "$name" = no-escape-fsharp ]] && build+=(-p:CopyLocalLockFileAssemblies=true)
    out="$work/${name//\//_}"
    dotnet build "$proj" -o "$out" "${build[@]}" > "$work/build.log" 2>&1 \
        || { cat "$work/build.log"; exit 2; }
    code=0
    # diagnostics: every spec fails, each also as file(line,col): error.
    options=(--report text)
    [ "$name" = self ] && options=(--report json --widths 32,64)
    [ "$name" = examples/count ] && options+=(--widths 32,64 --require-unconditional)
    [ "$name" = fsharp-purity ] && options+=(--fsharp-purity)
    [ "$name" = conversions ] && options+=(--widths 16,32,64)
    [ "$name" = runtime-operations ] && options+=(--widths 32,64)
    [ "$name" = array-limits ] && options+=(--widths 32,64 --ref "$out/ArrayTypes.dll")
    [[ "$name" = concurrency || "$name" = framework-values || "$name" = span-escape || "$name" = startup-fsharp || "$name" = validation-fsharp || "$name" = text-results-fsharp || "$name" = zero || "$name" = immutability || "$name" = immutability-fsharp || "$name" = functions-fsharp || "$name" = values-fsharp || "$name" = fstoolkit-fsharp || "$name" = choice-ambiguity || "$name" = choice-casts || "$name" = hierarchy || "$name" = hierarchy-fsharp || "$name" = no-escape || "$name" = no-escape-fsharp ]] && options+=(--widths 32,64)
    # Check the setup verdict independently of the generated MoveNext contract.
    [ "$name" = async-setup-guards ] && options+=(--only HiddenGuard --widths 32,64)
    [ "$name" = erased ] && options+=(--only TrustHiddenWriter --widths 32,64)
    case "$name" in
        diagnostics|vacuity|zero-vacuity|vacuity-fsharp|decisions|decisions-fsharp|histories|histories-fsharp|histories-unions|histories-payload|histories-records|equivalence|equivalence-fsharp|determinism|determinism-fsharp) options=(--report msbuild) ;;
        assumptions|assumptions-fsharp|inlined-contracts-fsharp|opaque|opaque-fsharp|trusted-contracts|trusted-contracts-fsharp) options=(--report msbuild --widths 32,64) ;;
        aggregates|histories-data-fsharp|histories-data-csharp|node-traversal|map-contracts-fsharp|fsharp/consumer) options+=(--widths 32,64) ;;
        inference|inference-fsharp) options+=(--infer) ;;
    esac
    [ "$name" = no-escape-fsharp ] && options+=(--ref "$out/FSharp.Core.dll")
    [ "$name" = replay ] && options+=(--replay)
    # Neighbour discovery intentionally skips reference assemblies.
    if [ "$name" = reference ]; then
        missing=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only BorrowShape --report text \
            > "$work/missing-type.txt" || missing=$?
        if [ "$missing" -ne 1 ] || ! grep -Fq 'skipped: ownership parameter type Shape needs RefTypes.dll, which was not found. Pass it with --ref' "$work/missing-type.txt"; then
            cat "$work/missing-type.txt"
            exit 1
        fi
        options+=(--ref "$out/RefTypes.dll")
    fi
    dotnet "$work/tool/DotNetProve.dll" "$out/$(basename "${proj%.*}").dll" "${options[@]}" > "$out.out" 2>&1 || code=$?
    if [ "$name" = self ]; then
        # Show the failed contracts instead of dumping the entire JSON report.
        mv "$out.out" "$out.json"
        # The CLI follows contracted dependencies. Check the F# reference
        # bodies directly as well, including the ones used by EquivalentTo.
        reports=("$out.json")
        for refname in EncodedSize ReferenceMask ReferenceSignExtend ReferenceCanFold EncodedBits; do
            dotnet "$work/tool/DotNetProve.dll" "$out/DotNetProve.Core.dll" \
                --only "$refname" --require-unconditional --widths 32,64 \
                --report json > "$work/$refname.json" || code=$?
            reports+=("$work/$refname.json")
        done
        python3 "$root/tests/self-coverage.py" "${reports[@]}" > "$out.out"
        if [ "$code" != 0 ]; then
            echo "Self-proof process exited with status $code" >&2
            exit 1
        fi
    fi
    # The checkout's path as literal text, whatever characters it has.
    ROOT="$root/" perl -pe 's/ \[[0-9]+ ms\]$//; s/\Q$ENV{ROOT}\E//g' "$out.out" > "$out.txt"
    echo "exit $code" >> "$out.txt"
    if [ "$name" = fsharp ]; then
        python3 "$root/tests/fsharp/scan-witness.py" "$out.txt"
    elif [ "$name" = functions-fsharp ]; then
        python3 "$root/tests/functions-fsharp/digit-witness.py" "$out.txt"
    fi
    if [ "$name" = diagnostics ]; then
        python3 "$root/tests/diagnostics/check.py" "$work/tool/DotNetProve.dll" "$out/Specs.dll" "$work"
    fi
    if [ "$mode" = "--update" ]; then
        cp "$out.txt" "$dir.expected"
        echo "updated ${dir#"$root"/}.expected"
    elif diff -u "$dir.expected" "$out.txt"; then
        echo "ok   $name"
    else
        echo "FAIL $name"
        status=1
    fi
    if [ "$name" = map-contracts-fsharp ]; then
        dotnet build "$root/tests/control-flow" -c Release -o "$work/control-flow" -v quiet
        dotnet "$work/tool/DotNetProve.dll" "$work/control-flow/Specs.dll" --widths 32,64 --report text > "$work/control-flow.txt" \
            || { cat "$work/control-flow.txt"; exit 1; }
        for width in 32 64; do
            for spec in Delimiters UntilMax Width; do
                grep -Fq "ok   $spec (nint $width): proved" "$work/control-flow.txt"
            done
            for spec in BadCase BadEntry NoProgress WrongWidth BadBackEdge; do
                grep -Fq "ok   $spec (nint $width): fails, as it must:" "$work/control-flow.txt"
            done
        done
    fi
    if [ "$name" = inlined-contracts-fsharp ]; then
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --check-callers --widths 32,64 --report text > "$work/plain.txt" || code=$?
        [ "$code" = 1 ] && [ "$(grep -c '^FAIL ' "$work/plain.txt")" = 20 ] && ! grep -Eq 'unrelated|^(ok   |FAIL )(MoveNext|Invoke) ' "$work/plain.txt" || { cat "$work/plain.txt"; exit 1; }
        for width in 32 64; do
            grep -Fq "ok   guardedCleanup (nint $width): proved (with the contracts of Orders::positiveCount)" "$work/plain.txt"
            grep -Fq "FAIL uncheckedCleanup (nint $width): breaks the Requires of Orders::positiveCount" "$work/plain.txt"
            grep -Fq "FAIL caughtPrecondition (nint $width): breaks the Requires of Orders::positiveCount" "$work/plain.txt"
            grep -Fq "ok   throughCleanup (nint $width): proved (with the contracts of Orders::positiveCount)" "$work/plain.txt"
            grep -Fq "ok   chain (nint $width): proved (with the contracts of Orders::throughCleanup)" "$work/plain.txt"
            grep -Fq "FAIL missingGuard (nint $width): breaks the Requires of Orders::positiveCount" "$work/plain.txt"
            grep -Fq "ok   guardedCount (nint $width): proved (with the contracts of Orders::positiveCount)" "$work/plain.txt"
            grep -Fq "ok   readLimit (nint $width): proved (with the contracts of Orders::positiveCount)" "$work/plain.txt"
            grep -Fq "FAIL badClause (nint $width): [Ownership] write through a shared borrow" "$work/plain.txt"
            grep -Fq "FAIL plain (nint $width): breaks the Requires of Orders::percent" "$work/plain.txt"
            grep -Fq "FAIL copiedPlain (nint $width): breaks a Requires inlined" "$work/plain.txt"
            grep -Fq "FAIL outside (nint $width): breaks the Requires of Orders::letter" "$work/plain.txt"
            grep -Fq "ok   safePlain (nint $width): proved" "$work/plain.txt"
            grep -Fq "ok   markedTask (nint $width): proved" "$work/plain.txt"
            grep -Fq "ok   safeTask (nint $width): proved" "$work/plain.txt"
            grep -Fq "FAIL plainTask (nint $width): breaks the Requires of Orders::percent" "$work/plain.txt"
            grep -Fq "ok   safeClosure (nint $width): proved" "$work/plain.txt"
            grep -Fq "FAIL plainClosure (nint $width): breaks the Requires of Orders::percent" "$work/plain.txt"
            grep -Eq "^FAIL returnedClosure \(nint $width\): skipped: did not run .*returnedClosure@.*::Invoke, which calls a method with a Requires" "$work/plain.txt"
        done
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --check-callers --only plainTask --widths 32,64 --report text > "$work/filtered.txt" || code=$?
        [ "$code" = 1 ] && [ "$(grep -c '^FAIL ' "$work/filtered.txt")" = 2 ] || { cat "$work/filtered.txt"; exit 1; }
        for width in 32 64; do
            grep -Fq "FAIL plainTask (nint $width): breaks the Requires of Orders::percent" "$work/filtered.txt"
        done
    fi
    if [[ "$name" = text-results-fsharp || "$name" = startup-fsharp || "$name" = fsharp || "$name" = csharp ]]; then
        check_replay() {
            local spec=$1 expected=$2
            dotnet "$work/tool/DotNetProve.dll" "$out/$(basename "${proj%.*}").dll" --only "$spec" --replay --report text \
                > "$work/replay-$spec.txt" || { cat "$work/replay-$spec.txt"; exit 1; }
            grep -Fxq "       replay #1 $expected" "$work/replay-$spec.txt" || { cat "$work/replay-$spec.txt"; exit 1; }
            echo "ok   replay $spec"
        }
    fi
    if [ "$name" = startup-fsharp ]; then
        check_replay onlySink 'confirmed (returned false using StringWriter)'
        check_replay clearRequiredBuffer 'confirmed (stored null)'
    fi
    if [ "$name" = text-results-fsharp ]; then
        dotnet fsi --exec "$dir/Witness.fsx" "$out.txt"
        check_replay positiveLength 'confirmed (Ensures failed)'
        check_replay swap 'confirmed (Ensures failed)'
        check_replay changedSuffix 'confirmed (returned false)'
        check_replay changedBytes 'confirmed (returned false)'
        check_replay unicodePastEnd 'confirmed (ArgumentOutOfRangeException)'
        check_replay bytesPastEnd 'confirmed (ArgumentOutOfRangeException)'
        check_replay charCountPastEnd 'confirmed (ArgumentOutOfRangeException)'
        check_replay byteCountPastEnd 'confirmed (ArgumentOutOfRangeException)'
        check_replay takePastEnd 'confirmed (InvalidOperationException)'
        check_replay skipPastEnd 'confirmed (ArgumentOutOfRangeException)'
        # Exercise the allocation guard without reserving a 2 GiB array in CI.
        DOTNET_GCHeapHardLimit=40000000 check_replay unicodeTooLong 'skipped (insufficient memory for a large Unicode decode)'
    fi
    if [ "$name" = validation-fsharp ]; then
        # F# can inline half's precondition into the task state machine.
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Validation.dll" --check-callers --only handler \
            --widths 32,64 --report json > "$work/clock.json" || code=$?
        [ "$code" = 1 ]
        python3 - "$work/clock.json" <<'PYTHON'
import json, sys
checks = json.load(open(sys.argv[1]))["checks"]
assert sorted(c["width"] for c in checks if c["method"] == "handler") == [32, 64], checks
for c in checks:
    if c["method"] != "handler": continue
    assert c["status"] == "refuted" and "Requires" in c["message"] and "n = -" in c["message"], c
    assert any(a["kind"] == "timeProvider" for a in c["assumptions"]), c
PYTHON
        dotnet "$work/tool/DotNetProve.dll" "$out/Validation.dll" --check-callers --only guardedHandler \
            --widths 32,64 --report text > "$work/guarded.txt"
        for width in 32 64; do
            grep -Fq "guardedHandler (nint $width): proved (conditional on the TimeProvider.GetUtcNow contract" "$work/guarded.txt"
        done
        echo "ok   clock reads in F# task callers"
    fi
    if [ "$name" = determinism-fsharp ]; then
        helper="$root/tests/reinterpret-helpers"
        dotnet build "$helper" -c Release -o "$out" -v quiet
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only addOne --widths 32,64 > "$work/safe-cast.txt"
        dotnet build "$helper" -c Release -o "$out" -v quiet -p:OrderDll="$out/Specs.dll"
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only addOne --widths 32,64 > "$work/record-cast.txt" || code=$?
        [ "$code" = 1 ]
        for width in 32 64; do
            grep -Fq "addOne (nint $width): proved (deterministic)" "$work/safe-cast.txt"
            grep -Fq "addOne (nint $width): skipped: [Deterministic] Helpers::Bits may reinterpret Stable/Order" "$work/record-cast.txt"
        done
        dotnet build "$helper" -c Release -o "$out" -v quiet -p:DefineConstants=OPEN_CAST
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only addOne --widths 32,64 > "$work/open-cast.txt" || code=$?
        [ "$code" = 1 ]
        for width in 32 64; do
            grep -Fq "addOne (nint $width): skipped: [Deterministic] Helpers::Bits may reinterpret Stable/Order" "$work/open-cast.txt"
        done
        dotnet build "$helper" -c Release -o "$out" -v quiet -p:DefineConstants=OPEN_POINTER
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only addOne --widths 32,64 > "$work/open-pointer.txt" || code=$?
        [ "$code" = 1 ]
        for width in 32 64; do
            grep -Fq "addOne (nint $width): skipped: [Deterministic] NativeValues::Open may reinterpret Stable/Order" "$work/open-pointer.txt"
        done
        echo "ok   generic casts, pointers and inline arrays in neighboring assemblies"
    fi
    if [ "$name" = hierarchy ]; then
        for spec in Unguarded Guarded GuardedLocal; do
            code=0
            dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --check-callers --only "$spec" --widths 32,64 \
                --report text > "$work/interface-callers.txt" || code=$?
            expected=0 verdict="ok   $spec (nint 64): proved"
            [ "$spec" != Unguarded ] || expected=1 verdict="FAIL $spec (nint 64): breaks the Requires of ICredit::Apply"
            [ "$code" = "$expected" ] && grep -Fq "$verdict" "$work/interface-callers.txt" \
                && grep -Fq "${verdict/64/32}" "$work/interface-callers.txt" || { cat "$work/interface-callers.txt"; exit 1; }
        done
        echo "ok   --check-callers applies interface contracts and guards around local functions"
    fi
    if [ "$name" = choice-ambiguity ]; then
        dotnet fsi --reference:"$out/Specs.dll" --exec "$dir/Runtime.fsx"
    fi
    if [ "$name" = histories-data-fsharp ]; then
        dotnet fsi --reference:"$out/Specs.dll" --exec "$dir/ChoiceRuntime.fsx"
    fi
    if [[ "$name" = histories-data-* ]]; then
        python3 "$root/tests/workflow-preservation.py" "$work/tool/DotNetProve.dll" "$out/Specs.dll" "$name"
    fi
    if [ "$name" = zero ]; then
        # Check the cast and its result within the solver limit from #489.
        check_movement MovedTile ChosenTile
        echo "ok   Zero coordinate checks with a 10-second query limit"
        bash "$root/tests/zero-regions/portable/check.sh" "$work/tool/DotNetProve.dll" "$work/regions"
        # Reject wrappers that ignore the offset or return an empty span for the full array.
        dotnet build "$root/tests/zero-lib" "${build[@]}" -p:DefineConstants=IGNORE_START \
            --artifacts-path "$work/offset-build" -o "$work/offset" > "$work/build.log" 2>&1 \
            || { cat "$work/build.log"; exit 2; }
        for spanSpec in AdjacentSlices Window WholeAndTail; do
            code=0
            dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --no-neighbours --only "$spanSpec" \
                --corelib "$out/System.Private.CoreLib.dll" --ref "$work/offset/BflatLib.dll" \
                --widths 32,64 --report text > "$work/offset.txt" || code=$?
            for width in 32 64; do
                if [ "$code" != 1 ] || ! grep -Fq "FAIL $spanSpec (nint $width): skipped: an unrecognized implementation of System.MemoryExtensions::AsSpan" "$work/offset.txt"; then
                    cat "$work/offset.txt"
                    exit 1
                fi
            done
        done
        echo "ok   Zero rejects altered array span wrappers"
        # The same callback can return normally on WASI, but a throw terminates it.
        dotnet build "$root/tests/zero-core" "${build[@]}" -p:DefineConstants=WASI \
            --artifacts-path "$work/wasi-build" -o "$work/wasi" > "$work/build.log" 2>&1 \
            || { cat "$work/build.log"; exit 2; }
        wasi=("$out/Specs.dll" --no-neighbours --corelib "$work/wasi/System.Private.CoreLib.dll"
              --ref "$out/BflatLib.dll" --widths 32 --report text)
        dotnet "$work/tool/DotNetProve.dll" "${wasi[@]}" --only Success > "$work/success.txt"
        grep -q 'Success (nint 32): proved' "$work/success.txt"
        code=0
        dotnet "$work/tool/DotNetProve.dll" "${wasi[@]}" --only Divide > "$work/divide.txt" || code=$?
        if [ "$code" != 1 ] || ! grep -q 'Catch.Run cannot recover System.DivideByZeroException on WebAssembly .* when divisor = 0 ' "$work/divide.txt"; then
            cat "$work/divide.txt"
            exit 1
        fi
        dotnet "$work/tool/DotNetProve.dll" "${wasi[@]}" --only Ready > "$work/ready.txt"
        grep -q 'Ready (nint 32): proved' "$work/ready.txt"
        code=0
        dotnet "$work/tool/DotNetProve.dll" "${wasi[@]}" --only Late > "$work/late.txt" || code=$?
        if [ "$code" != 1 ] || ! grep -q 'cannot suspend at Task.Yield on WebAssembly' "$work/late.txt"; then
            cat "$work/late.txt"
            exit 1
        fi
        dotnet "$work/tool/DotNetProve.dll" "${wasi[@]}" --only AlreadyCanceled > "$work/canceled.txt"
        grep -q 'AlreadyCanceled (nint 32): proved' "$work/canceled.txt"
        code=0
        dotnet "$work/tool/DotNetProve.dll" "${wasi[@]}" --only Reawait > "$work/await.txt" || code=$?
        if [ "$code" != 1 ] || ! grep -q 'cannot recover System.Threading.Tasks.TaskCanceledException on WebAssembly' "$work/await.txt"; then
            cat "$work/await.txt"
            exit 1
        fi
        # A newer core can recover runtime throws, but still cannot suspend.
        dotnet build "$root/tests/zero-core" "${build[@]}" -p:DefineConstants=WASI_RECOVERY \
            --artifacts-path "$work/wasi-recovery-build" -o "$work/wasi" > "$work/build.log" 2>&1 \
            || { cat "$work/build.log"; exit 2; }
        for check in Rejects Nested Requested Reawait; do
            dotnet "$work/tool/DotNetProve.dll" "${wasi[@]}" --only "$check" > "$work/recovery.txt"
            grep -q "$check (nint 32): proved" "$work/recovery.txt"
        done
        code=0
        dotnet "$work/tool/DotNetProve.dll" "${wasi[@]}" --only Late > "$work/late.txt" || code=$?
        if [ "$code" != 1 ] || ! grep -q 'cannot suspend at Task.Yield on WebAssembly' "$work/late.txt"; then
            cat "$work/late.txt"
            exit 1
        fi
        echo "ok   Zero WebAssembly callback return, recovery, cancellation and task suspension"
        # Reuse the very same spec against a core without Enumerable.Reverse.
        # Its assembly reference alone must not authorize the projection.
        dotnet build "$root/tests/zero-core" "${build[@]}" -p:DefineConstants=NO_REVERSE \
            --artifacts-path "$work/no-reverse-build" -o "$work/no-reverse" > "$work/build.log" 2>&1 \
            || { cat "$work/build.log"; exit 2; }
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --no-neighbours --only ReverseProjection \
            --corelib "$work/no-reverse/System.Private.CoreLib.dll" --ref "$out/BflatLib.dll" \
            --widths 32,64 --report text > "$work/no-reverse.txt" || code=$?
        for width in 32 64; do
            if [ "$code" != 1 ] || ! grep -Fq "FAIL ReverseProjection (nint $width): skipped: expected a node snapshot" "$work/no-reverse.txt"; then
                cat "$work/no-reverse.txt"
                exit 1
            fi
        done
        echo "ok   Zero rejects an unresolved node projection"
    fi
    if [ "$name" = self ]; then
        # Keep contracts for body mutations, which reject [NoOverflow] targets.
        # The self-proof above checks those markers. Omitting SELF_PROOF here
        # also isolates the mapping test below from additional caller proofs.
        dotnet build "$proj" -c Release -v quiet -p:SelfProof=true -p:DefineConstants=CONTRACTS_FULL \
            --artifacts-path "$work/map-build" -o "$work/map-base" > "$work/map-build.log" 2>&1 \
            || { cat "$work/map-build.log"; exit 2; }
        dotnet "$work/tool/DotNetProve.dll" "$work/map-base/DotNetProve.Core.dll" --mutate \
            --widths 32,64 --report json > "$work/core-mutations.json" \
            || { cat "$work/core-mutations.json"; exit 1; }
        python3 - "$work/core-mutations.json" "$out.json" <<'PYTHON'
import json, sys
with open(sys.argv[1], encoding="utf-8") as source:
    report = json.load(source)
if report["partial"] or report["errors"] or report["excludedSpecs"]:
    sys.exit("Incomplete F# mutation check")
for row in report["mutations"]:
    if row["status"] not in ("killed", "equivalent") or row["opaqueAssumptions"] or row["trustedContracts"]:
        sys.exit(f"Unchecked F# mutation: {row}")
with open(sys.argv[2], encoding="utf-8") as source:
    checks = json.load(source)["checks"]
for width in (32, 64):
    policies = {c["signature"] for c in checks if c["assembly"] == "DotNetProve.Core" and c["width"] == width}
    killed = {row["method"] for row in report["mutations"] if row["width"] == width and row["status"] == "killed"}
    missing = policies - killed
    if missing:
        sys.exit(f"No detected mutation at {width} bits for {missing}")
print("ok   F# policy mutations at both widths", report["counts"])
PYTHON
        dotnet "$work/tool/DotNetProve.dll" "$out/DotNetProve.Core.dll" --mutate-contracts \
            --only DotNetProve.Core.StorageLimits::StorageBytes --widths 32,64 > "$work/storage-guarantee.txt" \
            || { cat "$work/storage-guarantee.txt"; exit 1; }
        if [ "$(grep -c 'required  DotNetProve.Core.StorageLayout::ReferenceBytes(' "$work/storage-guarantee.txt")" != 2 ]; then
            cat "$work/storage-guarantee.txt"
            exit 1
        fi
        echo "ok   ReferenceBytes needs the StorageBytes guarantee at both widths"
        dotnet run --project "$dir" -c Release -- "$work/invalid.dll"
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$work/map-base/DotNetProve.Core.dll" --mutate-contracts \
            --only DotNetProve.Core.StorageLayout::InputGrowthLimit --widths 32,64 --report json > "$work/growth.json" || code=$?
        dotnet run --project "$dir" -c Release --no-build -- --references \
            "$work/tool/DotNetProve.dll" "$work/growth.json" > "$work/growth.csv"
        if [ "$code" != 1 ] || [ "$(grep -c '"32,64",1,1,"Proof::CheckInputGrowth .* Call LiveStorage.cs:' "$work/growth.csv")" != 4 ]; then
            cat "$work/growth.csv"
            exit 1
        fi
        echo "ok   mapped all four InputGrowthLimit clauses without caller proofs at both widths"
        # An F# helper with no checked caller in the stripped build must still
        # name its actual C# Release call site. In the full build both external
        # and library-only guarantees have checked callers.
        scan=(python3 "$root/scripts/scan-self-contracts.py" "$work/tool/DotNetProve.dll")
        "${scan[@]}" "$work/map-base/DotNetProve.dll" DotNetProve.Core.MachineRules::Spec > "$work/machine.json"
        dotnet run --project "$dir" -c Release --no-build -- --references \
            "$work/tool/DotNetProve.dll" "$work/machine.json" > "$work/machine.csv"
        grep -Eq '"32,64",1,1,"Proof::PrepareMachine .* Call StateMachines.cs:' "$work/machine.csv"
        for target in DotNetProve.Core.MachineRules::Spec DotNetProve.Core.QueryRules::wordMask; do
            "${scan[@]}" "$out/DotNetProve.dll" "$target" > "$work/covered.json"
            python3 - "$work/covered.json" "$target" <<'PYTHON'
import json, sys
rows = json.load(open(sys.argv[1]))["contracts"]
assert len(rows) == 2 and {r["width"] for r in rows} == {32, 64}, rows
assert all(r["method"].startswith(sys.argv[2] + "(") and r["status"] == "required" for r in rows), rows
PYTHON
        done
        echo "ok   mapped C# and F# callers of F# guarantees at both widths"
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$work/invalid.dll" --no-neighbours > "$work/invalid.txt" 2>&1 || code=$?
        if [ "$code" -ne 2 ] || ! grep -Eq '^prove: error PROVE002: Invalid IL: invalid 0x06[0-9a-f]{6} DecoderChecks/Sample::\.ctor\(Int32\)Void: truncated opcode at IL_' "$work/invalid.txt"; then
            cat "$work/invalid.txt"
            exit 1
        fi
        echo "ok   invalid IL identifies the constructor overload"
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$work/invalid.slot.dll" --no-neighbours > "$work/slot.txt" 2>&1 || code=$?
        if [ "$code" -ne 2 ] || ! grep -Eq '^prove: error PROVE002: Invalid IL: .*DecoderChecks/Sample::\.ctor\(Int32\)Void: invalid argument 2 at IL_0000' "$work/slot.txt"; then
            cat "$work/slot.txt"
            exit 1
        fi
        echo "ok   invalid IL identifies the undeclared slot"
        for test in generic empty locals; do
            case "$test" in
                generic) expected='Generic.*invalid argument 2 at IL_0000' ;;
                empty)   expected='Empty.*invalid local 0 at IL_0000' ;;
                locals)  expected='Locals.*invalid local 2 at IL_0002' ;;
            esac
            code=0
            dotnet "$work/tool/DotNetProve.dll" "$work/invalid.$test.dll" --no-neighbours > "$work/slot.txt" 2>&1 || code=$?
            if [ "$code" -ne 2 ] || ! grep -Eq "^prove: error PROVE002: Invalid IL: .*SlotCases::$expected" "$work/slot.txt"; then
                cat "$work/slot.txt"
                exit 1
            fi
        done
        echo "ok   generic argument and local signature bounds"
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$work/invalid.loops.dll" --no-neighbours \
            --widths 32,64 --report text > "$work/loops.txt" || code=$?
        for width in 32 64; do
            if [ "$code" -ne 1 ]; then
                cat "$work/loops.txt"
                exit 1
            fi
            for spec in Isolated Continue Break; do
                grep -Fq "ok   $spec (nint $width): proved" "$work/loops.txt" \
                    || { cat "$work/loops.txt"; exit 1; }
            done
            for spec in Read Store Address IntoLoad IntoBranch; do
                grep -Fq "FAIL $spec (nint $width): skipped: a loop condition must be read-only (Stloc_0 " "$work/loops.txt" \
                    || { cat "$work/loops.txt"; exit 1; }
            done
            for spec in IntoBody PastTest RepeatBody PastInvariant; do
                case "$spec" in
                    IntoBody) reason='a branch into an annotated loop' ;;
                    PastTest|RepeatBody) reason='an additional back edge or jump into the loop test' ;;
                    PastInvariant) reason='a branch across loop annotations' ;;
                esac
                grep -Fq "FAIL $spec (nint $width): skipped: $reason" "$work/loops.txt" \
                    || { cat "$work/loops.txt"; exit 1; }
            done
        done
        echo "ok   loop entry, test, back edges and isolated condition temporaries"
        python3 "$root/tests/usage/compare.py" "$work"
        if [ "$mode" = "--self" ]; then break; fi
    fi
    if [ "$name" = no-escape ]; then
        dotnet build "$root/tests/trust-policy" "${build[@]}" -o "$work/trust-cs"
        dotnet build "$root/tests/trust-policy/FSharp" "${build[@]}" -o "$work/trust-fs"
        python3 "$root/tests/trust-policy/check.py" "$work/tool/DotNetProve.dll" \
            "$work/trust-cs/Specs.dll" "$work/trust-fs/Specs.dll"
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only Publish --widths 64 \
            --report msbuild > "$work/escape.txt" || code=$?
        if [ "$code" -ne 1 ] || ! grep -Eq 'Rows.cs\([0-9]+,[0-9]+\): error PROVE001: Publish .*possible arena escape through an instance field' "$work/escape.txt"; then
            cat "$work/escape.txt"
            exit 1
        fi
        echo "ok   arena escape source diagnostic"
        dotnet build "$root/tests/receiver-hierarchy/Child" "${build[@]}" -o "$work/receiver-hierarchy" \
            > "$work/hierarchy.log" 2>&1 || { cat "$work/hierarchy.log"; exit 2; }
        python3 "$root/tests/receiver-hierarchy/check.py" "$work/tool/DotNetProve.dll" "$work/receiver-hierarchy"
        # The app uses the shared IConfiguration from ASP.NET Core on .NET 10
        # and from the base runtime on .NET 11. Its library targets .NET 8.
        installed_runtime_dir() {
            dotnet --list-runtimes | sed -n \
                "s/^$1 \\($2\\.[^ ]*\\) \\[\\(.*\\)\\]$/\\2\\/\\1/p" | tail -1
        }
        for major in 10 11; do
            [[ $(dotnet --version | cut -d. -f1) -ge "$major" ]] || continue
            framework=Microsoft.AspNetCore.App
            if [ "$major" = 11 ]; then framework=Microsoft.NETCore.App; fi
            runtimeDir=$(installed_runtime_dir "$framework" "$major")
            coreDir=$(installed_runtime_dir Microsoft.NETCore.App "$major")
            [[ -n "$runtimeDir" ]] || continue
            dotnet build "$root/tests/ownership-configuration" "${build[@]}" -o "$work/configuration$major" \
                -p:AppFramework="net$major.0" > "$work/configuration.log" 2>&1 || { cat "$work/configuration.log"; exit 2; }
            python3 "$root/tests/ownership-configuration/check.py" "$work/tool/DotNetProve.dll" \
                "$work/configuration$major/Specs.dll" "$runtimeDir/Microsoft.Extensions.Configuration.Abstractions.dll" \
                "$coreDir/System.Private.CoreLib.dll"
        done
        # Unoptimized code stores a null test in a local before it branches.
        dotnet build "$proj" -c Debug -p:Optimize=false -o "$work/debug-loans" -v quiet -nologo \
            > "$work/debug-loans.log" 2>&1 || { cat "$work/debug-loans.log"; exit 2; }
        for spec in MadeLate PoolReturnedEarly ReplaceReturned FillNull IsArray ReturnMaybeRented; do
            dotnet "$work/tool/DotNetProve.dll" "$work/debug-loans/Specs.dll" --only "$spec" \
                --report text > "$work/debug-loan.txt" || { cat "$work/debug-loan.txt"; exit 1; }
            grep -Fq "ok   $spec (nint 64): proved" "$work/debug-loan.txt" || { cat "$work/debug-loan.txt"; exit 1; }
        done
        echo "ok   ownership of null-tested arrays in Debug builds"
        # Inference cannot model this signature. Its lifetime proof still applies.
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only Count --infer --widths 32,64 \
            --report text > "$work/escape-infer.txt" || { cat "$work/escape-infer.txt"; exit 1; }
        for width in 32 64; do
            grep -Fq "ok   Count (nint $width): proved" "$work/escape-infer.txt"
        done
        echo "ok   arena lifetime proof with inference enabled"
        # With the reader's library loaded, a class derived from DbDataReader
        # can be followed. Its own members must not be trusted.
        runtime=$(dotnet --list-runtimes | sed -n 's/^Microsoft\.NETCore\.App \(10\.[^ ]*\) \[\(.*\)\]$/\2\/\1/p' | tail -1)
        for spec in OwnReader HiddenReader ReadOwnReader ReadHiddenReader ReadEarlierReader ReadGivenReader ReadThroughHelper ReaderName; do
            code=0
            dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only "$spec" --widths 64 \
                --ref "$runtime/System.Data.Common.dll" --report text > "$work/reader.txt" || code=$?
            if [ "$code" -ne 1 ] || ! grep -Eq "FAIL $spec .*(static field at|making a data reader|a data reader class of the program's own)" "$work/reader.txt"; then
                cat "$work/reader.txt"
                exit 1
            fi
        done
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only CloseReader --widths 64 \
            --ref "$runtime/System.Data.Common.dll" > "$work/reader.txt" || { cat "$work/reader.txt"; exit 1; }
        echo "ok   readers of the program's own are not trusted"
        # The same when only a base class, a type parameter or an unread
        # assembly says so. A .NET Standard helper is still followed.
        dotnet build "$root/tests/no-escape-readers" "${build[@]}" \
            --artifacts-path "$work/readers-build" -o "$work/readers" > "$work/build.log" 2>&1 \
            || { cat "$work/build.log"; exit 2; }
        rm "$work/readers/Kept.dll"
        dotnet build "$root/tests/no-escape-readers/Split" "${build[@]}" \
            --artifacts-path "$work/split-build" -o "$work/split" > "$work/build.log" 2>&1 \
            || { cat "$work/build.log"; exit 2; }
        cp "$work/split/Old.dll" "$work/split/New.dll" "$work/readers/"
        for ref in "" "$runtime/System.Data.Common.dll"; do
            for spec in PlainStandard PlainUsing PlainField PlainClasses PlainParameter PlainReader PlainSealed PlainInherited PlainListener PlainMoved PlainCopied NotLoaded GivenSealed NameTwice MovedAway InheritedElsewhere DecidedElsewhere BuiltInName TypeParameter IndirectParameter InList InPage InOwnList DerivedHere FileLocal; do
                code=0
                dotnet "$work/tool/DotNetProve.dll" "$work/readers/Readers.dll" --only "$spec" --widths 64 \
                    ${ref:+--ref "$ref"} --report text > "$work/reader.txt" || code=$?
                case $spec in
                    Plain*) [ "$code" -eq 0 ] ;;
                    *) [ "$code" -eq 1 ] && grep -Eq "FAIL $spec .*skipped: \[(NoEscape|Ownership)\]" "$work/reader.txt" ;;
                esac || { cat "$work/reader.txt"; exit 1; }
            done
        done
        echo "ok   readers that may be the program's own are not trusted"
    fi
    if [ "$name" = no-escape-fsharp ]; then
        # The F# entry point calls through two helpers in the C# assembly.
        # --only must still locate the actual write in that dependency.
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Rows.dll" --only retainInLibrary --widths 64 \
            --report msbuild > "$work/escape-helper.txt" || code=$?
        if [ "$code" -ne 1 ] || ! grep -Eq 'Rows.cs\([0-9]+,[0-9]+\): error PROVE001: retainInLibrary .*static field at RowHelpers::Remember' "$work/escape-helper.txt"; then
            cat "$work/escape-helper.txt"
            exit 1
        fi
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Rows.dll" --only measureInLibrary --widths 64 \
            --no-neighbours --report text > "$work/escape-missing.txt" || code=$?
        if [ "$code" -ne 1 ] || ! grep -Fq 'skipped: [NoEscape] unmodelled call to RowHelpers::Measure' "$work/escape-missing.txt"; then
            cat "$work/escape-missing.txt"
            exit 1
        fi
        echo "ok   cross-assembly escape diagnostics and missing helpers"

        # A Release build can erase the call to consume. Even --only on
        # the caller must decline to prove that an alias remains usable.
        dotnet build "$proj" "${build[@]}" -p:DefineConstants=ALLOW_INLINE_MOVE \
            --artifacts-path "$work/inline-build" -o "$work/inline" > "$work/build.log" 2>&1 \
            || { cat "$work/build.log"; exit 2; }
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$work/inline/Rows.dll" --only afterMove --widths 64 \
            --report text > "$work/inline.txt" || code=$?
        if [ "$code" -ne 1 ] || ! grep -Fq 'skipped: F# ownership contracts require MethodImplOptions.NoInlining on consume' "$work/inline.txt"; then
            cat "$work/inline.txt"
            exit 1
        fi
        echo "ok   missing F# ownership boundary"

        dotnet build "$proj" "${build[@]}" -p:DefineConstants=ALLOW_INLINE_REF \
            --artifacts-path "$work/inline-ref-build" -o "$work/inline-ref" > "$work/build.log" 2>&1 \
            || { cat "$work/build.log"; exit 2; }
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$work/inline-ref/Rows.dll" --only addSameElement --widths 32,64 \
            --report text > "$work/inline-ref.txt" || code=$?
        if [ "$code" -ne 1 ] || [ "$(grep -Fc 'skipped: F# ownership contracts require MethodImplOptions.NoInlining on addBoth' "$work/inline-ref.txt")" -ne 2 ]; then
            cat "$work/inline-ref.txt"
            exit 1
        fi
        echo "ok   missing F# scalar reference boundary"

        # The erased helper can also live in another F# assembly. Only that
        # assembly shows the missing attribute, so it has to be read.
        dotnet build "$root/tests/ownership-inline/Caller" "${build[@]}" \
            --artifacts-path "$work/library-build" -o "$work/library" > "$work/build.log" 2>&1 \
            || { cat "$work/build.log"; exit 2; }
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$work/library/Caller.dll" --widths 64 \
            --report text > "$work/library.txt" || code=$?
        if [ "$code" -ne 1 ] || ! grep -Fq 'afterLibraryMove (nint 64): skipped: F# ownership contracts require MethodImplOptions.NoInlining on consume in Library' "$work/library.txt"; then
            cat "$work/library.txt"
            exit 1
        fi
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$work/library/Caller.dll" --no-neighbours --widths 64 \
            --report text > "$work/library-missing.txt" || code=$?
        if [ "$code" -ne 1 ] || ! grep -Fq 'afterLibraryMove (nint 64): skipped: F# ownership checks need Library.dll' "$work/library-missing.txt"; then
            cat "$work/library-missing.txt"
            exit 1
        fi
        # A name alone does not make a library part of the framework.
        dotnet build "$root/tests/ownership-inline/Caller" "${build[@]}" -p:LibraryName=System.Library \
            --artifacts-path "$work/named-build" -o "$work/named" > "$work/build.log" 2>&1 \
            || { cat "$work/build.log"; exit 2; }
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$work/named/Caller.dll" --no-neighbours --widths 64 \
            --report text > "$work/named.txt" || code=$?
        if [ "$code" -ne 1 ] || ! grep -Fq 'afterLibraryMove (nint 64): skipped: F# ownership checks need System.Library.dll' "$work/named.txt"; then
            cat "$work/named.txt"
            exit 1
        fi
        echo "ok   F# ownership boundary in a referenced assembly"
    fi
    if [ "$name" = array-limits ]; then
        # No fallback to a local type with the same name when the
        # external enum's defining assembly is missing.
        missing=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --no-neighbours \
            --widths 32,64 --report text > "$work/missing.out" || missing=$?
        perl -pe 's/ \[[0-9]+ ms\]$//' "$work/missing.out" > "$work/missing.txt"
        echo "exit $missing" >> "$work/missing.txt"
        diff -u "$out.txt" "$work/missing.txt"
        echo "ok   array-limits without dependency"
        # No dependency or CoreLib. A qualified primitive name alone
        # does not establish the width of an external enum.
        for spec in ExternalPrimitive ExternalPrimitiveField ExternalScalar GuardedAllocation; do
            case "$spec" in
                ExternalPrimitive*) type=System.UInt32 ;;
                *) type=System.Int16 ;;
            esac
            PROVE_ONLY="$spec" PROVE_WIDTHS=32,64 PROVE_REPORT=text \
                dotnet "$work/tool/DotNetProve.dll" --raw "${Z3:-z3}" "$out/Specs.dll" > "$work/raw.txt" \
                || { cat "$work/raw.txt"; exit 1; }
            for width in 32 64; do
                grep -Fq "ok   $spec (nint $width): skipped, as it must: ambiguous element type $type" "$work/raw.txt" \
                    || { cat "$work/raw.txt"; exit 1; }
            done
        done
        echo "ok   raw array element scopes"
        # Rename the unsigned dependency to mscorlib in the metadata
        # string heap, keeping offsets intact. Neither raw mode nor a
        # loaded CoreLib should lend it the real UInt32's storage width.
        perl -0777 -pe 's/\x00ArrayTypes\x00/\x00mscorlib\x00\x00\x00/g or die "missing ArrayTypes"' \
            "$out/Specs.dll" > "$work/namesake.dll"
        for spec in ExternalPrimitive ExternalPrimitiveField; do
            PROVE_ONLY="$spec" PROVE_WIDTHS=32,64 PROVE_REPORT=text \
                dotnet "$work/tool/DotNetProve.dll" --raw "${Z3:-z3}" "$work/namesake.dll" > "$work/raw.txt" \
                || { cat "$work/raw.txt"; exit 1; }
            dotnet "$work/tool/DotNetProve.dll" "$work/namesake.dll" --no-neighbours \
                --only "$spec" --widths 32,64 --report text > "$work/core.txt" \
                || { cat "$work/core.txt"; exit 1; }
            for width in 32 64; do
                for report in raw core; do
                    grep -Fq "ok   $spec (nint $width): skipped, as it must: ambiguous element type System.UInt32" "$work/$report.txt" \
                        || { cat "$work/$report.txt"; exit 1; }
                done
            done
        done
        echo "ok   unsigned framework namesake"
        for spec in Exceeds16BitPayload StringCapacityTooLarge IntCapacityTooLarge Combined16BitPayload ExtraReferencePair; do
            case "$spec" in
                Combined16BitPayload|ExtraReferencePair) reason="keeps arrays live beyond the target address space" ;;
                *) reason="makes an array too large for the target address space" ;;
            esac
            narrow=0
            dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only "$spec" \
                --widths 16 --report text > "$work/narrow.txt" || narrow=$?
            if [ "$narrow" -ne 1 ] || ! grep -Fq "FAIL $spec (nint 16): $reason" "$work/narrow.txt"; then
                cat "$work/narrow.txt"
                exit 1
            fi
        done
        echo "ok   16-bit array and list payloads"
        echo "ok   16-bit simultaneous payloads"
        for spec in NegativeArrayLength MissingLongInput MissingLongAlias; do
            dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only "$spec" \
                --widths 16 --report text > "$work/length.txt" || { cat "$work/length.txt"; exit 1; }
            grep -Fq "ok   $spec (nint 16): fails, as it must: reads an array length outside the signed 16-bit range" "$work/length.txt" \
                || { cat "$work/length.txt"; exit 1; }
        done
        for spec in LongAny LongAll LongSum LongAggregate LongAsSpan LongSpanCtor LongImplicitSpan; do
            code=0
            dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only "$spec" \
                --widths 16 --report text > "$work/length.txt" || code=$?
            if [ "$code" -ne 1 ] || ! grep -Fq "FAIL $spec (nint 16): reads an array length outside the signed 16-bit range" "$work/length.txt"; then
                cat "$work/length.txt"
                exit 1
            fi
        done
        for spec in EmptyNullSpan ImplicitNullSpan AtSignedLimit NativeSpanCanBeLong CopyStringReferences StringCapacityFits MissingStringInput LastReferencePair; do
            dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only "$spec" \
                --widths 16 --report text > "$work/length.txt" || { cat "$work/length.txt"; exit 1; }
            grep -Fq "ok   $spec (nint 16):" "$work/length.txt" || { cat "$work/length.txt"; exit 1; }
        done
        echo "ok   16-bit managed lengths"
    fi
    if [ "$name" = csharp ]; then
        check_replay WrongFrame 'confirmed (Ensures failed)'
        check_replay BranchInOld 'confirmed (Ensures failed)'
        check_replay BadOldIndex 'confirmed (IndexOutOfRangeException)'
        grep -Fxq '       replay #2 confirmed (IndexOutOfRangeException)' "$work/replay-BadOldIndex.txt"
        # Change only the serialized System.Type argument. Keep the length
        # of the blob and the real checked arithmetic in the method intact.
        perl -0777 -pe 's/(System\.OverflowException, System\.Runtime, Version=[\d.]+, Culture=neutral, PublicKeyToken=)b03f5f7f11d50a3a/${1}null            /g or die "missing OverflowException"' \
            "$out/Specs.dll" > "$work/unsigned-exception.dll"
        for spec in AllowedOverflow RequiredOverflow; do
            code=0
            dotnet "$work/tool/DotNetProve.dll" "$work/unsigned-exception.dll" --no-neighbours \
                --only "$spec" --report text > "$work/unsigned-exception.txt" || code=$?
            if [ "$code" != 1 ] || ! grep -q "FAIL $spec .*skipped: .*needs a supported framework exception type, got System.OverflowException" "$work/unsigned-exception.txt"; then
                cat "$work/unsigned-exception.txt"
                exit 1
            fi
        done
        echo "ok   unsigned exception namesake"
        python3 "$root/tests/division-facts.py" "$work/tool/DotNetProve.dll" "$out/Specs.dll"
        python3 "$root/tests/product-facts.py" "$work/tool/DotNetProve.dll" "$out/Specs.dll"
        python3 "$root/tests/flat-grid.py" "$work/tool/DotNetProve.dll"
        python3 "$root/tests/object-limit.py" "$work/tool/DotNetProve.dll" "$out/Specs.dll"
        # Without CoreLib IL, the guard models must preserve untouched memory
        # and still account for writes after the guards in the same method.
        for spec in GuardDoesNotWrite GuardedWriteIsLocal GuardedWriteIsVisible; do
            PROVE_ONLY="$spec" PROVE_WIDTHS=32,64 PROVE_REPORT=text \
                dotnet "$work/tool/DotNetProve.dll" --raw "${Z3:-z3}" "$out/Specs.dll" > "$work/guard.txt" \
                || { cat "$work/guard.txt"; exit 1; }
            for width in 32 64; do
                grep -Fq "ok   $spec (nint $width):" "$work/guard.txt" || { cat "$work/guard.txt"; exit 1; }
            done
        done
        echo "ok   argument guards without CoreLib IL"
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

        # Roslyn emits a store/load of the branch condition in Debug.
        # Check positive proofs, genuine failures and a mutating guard.
        dotnet build "$proj" -c Debug -p:Optimize=false -o "$work/debug-loops" -v quiet -nologo \
            > "$work/debug-build.log" 2>&1 || { cat "$work/debug-build.log"; exit 2; }
        for spec in Down CountTo BadStep Stuck GuardWrites BooleanLocal; do
            dotnet "$work/tool/DotNetProve.dll" "$work/debug-loops/Specs.dll" --only "$spec" \
                --widths 32,64 --report text > "$work/debug-loop.txt" || { cat "$work/debug-loop.txt"; exit 1; }
            for width in 32 64; do
                grep -Fq "ok   $spec (nint $width):" "$work/debug-loop.txt" \
                    || { cat "$work/debug-loop.txt"; exit 1; }
            done
        done
        echo "ok   C# Debug loop conditions"
    fi
    if [ "$name" = fsharp ]; then
        # Optimized tail recursion must retain the outer call's OldValue.
        check_replay miscount 'confirmed (Ensures failed)'
        check_replay tooMany 'confirmed (ArgumentException)'
        check_replay emptyLast 'confirmed (ArgumentException)'
        check_replay unchanged 'confirmed (Ensures failed)'
        # Reuse branch facts both directly (#448) and across struct returns (#471).
        check_movement move positions tuplePositions recordPositions calculatedPositions normalizedPositions
        echo "ok   F# coordinate checks with a 10-second query limit"
        dotnet fsi --reference:"$out/Specs.dll" --exec "$dir/RecordRuntime.fsx"
        echo "ok   F# record fold and null comparisons at runtime"
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only subtractsFreelance --replay \
            --report text > "$work/record-witness.txt"
        grep -Fq 'replay #1 confirmed (returned false)' "$work/record-witness.txt"
        echo "ok   F# record counterexample and replay"
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only losesOldBoundary --replay \
            --report text > "$work/cutoff-witness.txt"
        grep -Fq 'replay #1 confirmed (returned false)' "$work/cutoff-witness.txt"
        echo "ok   F# subsequence counterexample and replay"
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only wrongRaise --replay \
            --report text > "$work/mapped-witness.txt"
        grep -Fq 'replay #1 confirmed (returned false)' "$work/mapped-witness.txt"
        echo "ok   F# mapped salary counterexample and replay"
        # Debug can retain calls to Option.isSome and Result.isOk instead
        # of lowering the tests to null checks and tag reads.
        dotnet build "$proj" -c Debug -p:Optimize=false -o "$work/debug-cases" -v quiet -nologo \
            > "$work/debug-cases.log" 2>&1 || { cat "$work/debug-cases.log"; exit 2; }
        dotnet "$work/tool/DotNetProve.dll" "$work/debug-cases/Specs.dll" --only caseTests \
            --widths 32,64 --report text > "$work/cases.txt" || { cat "$work/cases.txt"; exit 1; }
        for width in 32 64; do
            grep -Fq "ok   caseTests (nint $width): proved" "$work/cases.txt" \
                || { cat "$work/cases.txt"; exit 1; }
        done
        echo "ok   F# Debug option and result tests"
        dotnet fsi --exec "$root/tests/conversions/InitializerChecks.fsx" "$work"
        for test in missing-flag wrong-length truncated-data interface-storage invalid-packing \
                    inline-storage byref-storage direct-writer alias-writer; do
            spec=ConstantPredicateStops
            case "$test" in
                missing-flag) reason='invalid array initializer field' ;;
                truncated-data) reason='truncated array initializer data' ;;
                interface-storage|invalid-packing|inline-storage|byref-storage) reason='invalid array initializer storage type' ;;
                direct-writer|alias-writer)
                    spec=initializedIntegers
                    reason='potentially writable array initializer data' ;;
                wrong-length) reason='an array initializer with a different storage size' ;;
            esac
            code=0
            dotnet "$work/tool/DotNetProve.dll" "$work/$test.dll" --no-neighbours \
                --only "$spec" --widths 16,32,64 --report text > "$work/initializer.txt" || code=$?
            for width in 16 32 64; do
                if [ "$code" -ne 1 ] || ! grep -Fq "FAIL $spec (nint $width): skipped: $reason" "$work/initializer.txt"; then
                    cat "$work/initializer.txt"
                    exit 1
                fi
            done
        done
        echo "ok   invalid array initializers"
        # The same console effects must be recognized when the resolver
        # can see the actual framework method bodies.
        console=$(dotnet --list-runtimes | sed -nE 's|^Microsoft\.NETCore\.App ([^ ]+) \[(.*)\]$|\2/\1/System.Console.dll|p' | tail -1)
        for lang in csharp fsharp; do
            print=Print
            refs=(--ref "$console")
            if [ "$lang" = fsharp ]; then
                print=print
                refs+=(--ref "$work/tool/FSharp.Core.dll")
            fi
            dotnet "$work/tool/DotNetProve.dll" "$work/$lang/Specs.dll" --only "$print" --report text "${refs[@]}" > "$work/console.txt" \
                || { cat "$work/console.txt"; exit 1; }
            grep -Fq 'violates [Pure]: writes to the console' "$work/console.txt"
        done
        echo "ok   console effects with framework assemblies loaded"
        bash "$dir/constructor-branch.sh" "$work"
        # The overflow site is a loop in some F# builds and a delegate in
        # others. ProveFails checks every diagnostic in both forms.
        dotnet build "$dir/filtered-scans/Scans.fsproj" -c Release -o "$work/scans" \
            --artifacts-path "$work/scan-build" -v quiet -nologo
        dotnet "$work/tool/DotNetProve.dll" "$work/scans/Scans.dll" \
            --widths 16,32,64 --report text > "$work/scans.txt" || { cat "$work/scans.txt"; exit 1; }
        for width in 16 32 64; do
            for spec in overflowAfterMatch overflowAfterMiss stopBeforeOverflow overflowNative wrongNative; do
                grep -Fq "ok   $spec (nint $width): fails, as it must:" "$work/scans.txt" \
                    || { cat "$work/scans.txt"; exit 1; }
            done
            for spec in unsignedNative signedNative; do
                grep -Fq "ok   $spec (nint $width): proved" "$work/scans.txt" \
                    || { cat "$work/scans.txt"; exit 1; }
            done
        done
        echo "ok   F# filtered predicate scans"
        # Both optimized loops and FSharp.Core calls can consume ldlen
        # without executing it in Step.
        for spec in reduceLongBytes scanLongBytes foldLongBytes; do
            code=0
            dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only "$spec" \
                --widths 16,32 --report text > "$work/loop-length.txt" || code=$?
            if [ "$code" -ne 1 ] ||
                ! grep -Fq "FAIL $spec (nint 16): reads an array length outside the signed 16-bit range" "$work/loop-length.txt" ||
                ! grep -Fq "ok   $spec (nint 32): proved" "$work/loop-length.txt"; then
                cat "$work/loop-length.txt"
                exit 1
            fi
        done
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only foldAtSignedLimit \
            --widths 16 --report text > "$work/loop-length.txt" || { cat "$work/loop-length.txt"; exit 1; }
        grep -Fq "ok   foldAtSignedLimit (nint 16): proved" "$work/loop-length.txt" \
            || { cat "$work/loop-length.txt"; exit 1; }
        echo "ok   F# array loop lengths"
        # Reads in the loop must survive the summary, including reads at
        # different indices. Empty and short-circuited paths count nothing.
        for spec in scanLiveRead scanDifferentIndices sumLiveRead; do
            code=0
            dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only "$spec" \
                --widths 32 --report text > "$work/live-loop.txt" || code=$?
            if [ "$code" -ne 1 ] ||
                ! grep -Fq "FAIL $spec (nint 32): keeps arrays live beyond the target address space" "$work/live-loop.txt"; then
                cat "$work/live-loop.txt"
                exit 1
            fi
        done
        # Over eight items the reduction is an approximation. A possible
        # overlap must prevent a proof, without claiming a concrete failure.
        for spec in foldLiveIterations sumLiveIterations sumLiveProjection; do
            code=0
            dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only "$spec" \
                --widths 32 --report text > "$work/live-loop.txt" || code=$?
            if [ "$code" -ne 1 ] ||
                ! grep -Eq "^FAIL $spec \(nint 32\): skipped: (fold invariant|integer sum bounds) inconclusive: keeps arrays live beyond the target address space" "$work/live-loop.txt"; then
                cat "$work/live-loop.txt"
                exit 1
            fi
        done
        for spec in scanEmpty scanStoppedBeforeRead sumUnusedBranch foldExclusiveBuffers; do
            dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only "$spec" \
                --widths 32 --report text > "$work/live-loop.txt" || { cat "$work/live-loop.txt"; exit 1; }
            grep -Fq "ok   $spec (nint 32): proved" "$work/live-loop.txt" || { cat "$work/live-loop.txt"; exit 1; }
        done
        echo "ok   F# array loop storage"
    fi
    if [ "$name" = fstoolkit-fsharp ]; then
        dotnet fsi --reference:"$out/FsToolkit.ErrorHandling.dll" --reference:"$out/Specs.dll" --exec "$dir/Runtime.fsx"
        # A three-field form has fewer than ten quantifiers. It should
        # share its string constraints just like a larger form.
        mkdir "$work/address-queries"
        TMPDIR="$work/address-queries" PROVE_KEEP=1 dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" \
            --only readAddress --widths 64 --report text > "$work/address.txt" 2>&1 \
            || { cat "$work/address.txt"; exit 1; }
        awk '
            FNR == 1 { form = checks = 0 }
            /^\(declare-fun in_form_mem / { form = 1 }
            form && $0 == "(check-sat)" && ++checks >= 8 { found = 1 }
            END { exit !found }
        ' "$work/address-queries"/*.smt2 || { echo "Missing incremental checks for readAddress"; exit 1; }
        echo "ok   three-field validation shares string constraints"
        # Guard the query shape rather than wall-clock time. Repeating
        # ackermannize_bv per obligation made an eight-field form take seconds.
        mkdir "$work/validation-queries"
        TMPDIR="$work/validation-queries" PROVE_KEEP=1 dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" \
            --only allErrorsOkMeansPresent --widths 64 --report text > "$work/validation.txt" 2>&1 \
            || { cat "$work/validation.txt"; exit 1; }
        if ! grep -Fqx '(check-sat)' "$work/validation-queries"/*.smt2 ||
            grep -Fq 'ackermannize_bv' "$work/validation-queries"/*.smt2; then
            cat "$work/validation.txt"
            echo "Expected incremental checks for multi-field validation"
            exit 1
        fi
        echo "ok   multi-field validation reuses string constraints"
        dotnet build "$root/tests/parsed-texts" -c Release -o "$work/parsed-texts" -v quiet
        # An assumption can use the same tactic without an obligation marker.
        # A quantified retry uses a shorter timeout.
        has_text_pass() {
            awk -v require_quantifier="${2:-0}" '
                FNR == 1 { budget = marker = quantified = 0 }
                index($0, "(forall ") { quantified = 1 }
                $0 == "(set-option :timeout 30000)" { budget = 1 }
                /^\(echo "#[0-9]+"\)$/ { marker = 1 }
                /^\(check-sat/ {
                    if (budget && marker && (!require_quantifier || quantified) &&
                        $0 == "(check-sat-using (then simplify propagate-values solve-eqs smt))") found = 1
                    marker = 0
                }
                END { exit !found }
            ' "$1"/*.smt2
        }
        # Expanding quantified string loops here made SplitArgs take minutes.
        mkdir "$work/split-queries"
        TMPDIR="$work/split-queries" PROVE_KEEP=1 dotnet "$work/tool/DotNetProve.dll" "$work/self/DotNetProve.dll" \
            --only SplitArgs --widths 64 --timeout 30 > "$work/split.txt" 2>&1 || { cat "$work/split.txt"; exit 1; }
        grep -Fq 'ok   SplitArgs (nint 64): proved' "$work/split.txt"
        if has_text_pass "$work/split-queries"; then
            echo "Unexpected text result pass on a quantified string loop"
            exit 1
        fi
        for width in 32 64; do
            queries="$work/parsed-queries-$width"
            mkdir "$queries"
            TMPDIR="$queries" PROVE_KEEP=1 dotnet "$work/tool/DotNetProve.dll" "$work/parsed-texts/Specs.dll" \
                --widths "$width" --timeout 30 --report text > "$work/parsed.txt" 2>&1 || { cat "$work/parsed.txt"; exit 1; }
            has_text_pass "$queries" 1 || { echo "Missing quantified parsed text obligation pass at $width bits"; exit 1; }
            for method in readTimes copyTimes; do
                grep -F "ok   $method (nint $width): proved" "$work/parsed.txt" | grep -q 'Regex.Replace contract'
            done
            grep -Fq "ok   swapped (nint $width): fails, as it must: breaks its Ensures" "$work/parsed.txt"
            grep -F "ok   swappedPair (nint $width): fails, as it must: breaks its Ensures" "$work/parsed.txt" \
                | grep -F '2001-02-03T04:05:06+00:00' | grep -Fq '2001-02-04T04:05:06+00:00'
            grep -F "ok   lastTimestamp (nint $width): fails, as it must: returns false" "$work/parsed.txt" \
                | grep -Fq '2001-02-03T04:05:06+00:00'
            # A many-field confirmation must get more than the small
            # retry budget even when the local solver happens to be fast.
            awk '
                FNR == 1 { budget = 0 }
                $2 == ":timeout" { budget = $3 + 0 }
                /^\(define-fun sampleInput/ && budget > 3000 && budget <= 15000 { found = 1 }
                END { exit !found }
            ' "$queries"/*.smt2 || { echo "Missing bounded multi-field confirmation"; exit 1; }
        done
        echo "ok   parsed text retries preserve regex assumptions at both widths"
        # Release inlines the option builder. Debug exercises its base constructor.
        dotnet build "$proj" -c Debug -p:Optimize=false -o "$work/debug-fstoolkit" -v quiet -nologo \
            > "$work/debug-fstoolkit.log" 2>&1 || { cat "$work/debug-fstoolkit.log"; exit 2; }
        dotnet "$work/tool/DotNetProve.dll" "$work/debug-fstoolkit/Specs.dll" --widths 32,64 --only increment --report text \
            > "$work/debug-fstoolkit.txt" || { cat "$work/debug-fstoolkit.txt"; exit 1; }
        for width in 32 64; do
            grep -Fq "ok   increment (nint $width): proved" "$work/debug-fstoolkit.txt"
        done
        echo "ok   FsToolkit runtime examples and Debug option builder"
    fi
    if [ "$name" = functions-fsharp ]; then
        # The length guarantee catches unsafe indexing but permits a
        # different separator. Every surviving change needs a real input.
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --mutate --only secondPart --widths 32,64 \
            --solver-memory 256 --jobs 2 > "$work/split-mutations.txt" || code=$?
        [ "$code" = 1 ] || { cat "$work/split-mutations.txt"; exit 1; }
        for width in 32 64; do
            grep -F "survived  Split::secondPart(String)String (nint $width)" "$work/split-mutations.txt" | grep -Fq '46 -> 45'
            grep -Fq "killed  Split::secondPart(String)String (nint $width)" "$work/split-mutations.txt"
        done
        if grep -q inconclusive "$work/split-mutations.txt"; then cat "$work/split-mutations.txt"; exit 1; fi
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --mutate --only secondPart --widths 64 \
            --solver-memory 1 > "$work/split-oom.txt" || code=$?
        [ "$code" = 1 ] || { cat "$work/split-oom.txt"; exit 1; }
        grep -Fq 'out of memory (--solver-memory 1 MB per process)' "$work/split-oom.txt"
        grep -Eq '^([1-9][0-9]*) mutations: \1 inconclusive$' "$work/split-oom.txt"
        echo "ok   split mutations distinguish separator changes and unsafe indexing"
        dotnet fsi --reference:"$out/Specs.dll" --exec "$dir/Runtime.fsx"
        # A 65,534-byte array and the one-reference capture need 65,536 bytes.
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only liveCapture --widths 16 --report text \
            > "$work/live-capture.txt" || code=$?
        if [ "$code" -ne 1 ] || ! grep -Fq "FAIL liveCapture (nint 16): keeps arrays live beyond the target address space" "$work/live-capture.txt"; then
            cat "$work/live-capture.txt"
            exit 1
        fi
        # A single culture component can occupy the whole 16-bit string.
        for spec in longSign longDecimalSeparator longDoubleSeparator; do
            dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only "$spec" --widths 16 --report text \
                > "$work/format-length.txt" || { cat "$work/format-length.txt"; exit 1; }
            grep -Fq "ok   $spec (nint 16): fails, as it must: formats a number longer than .NET allows" \
                "$work/format-length.txt" || { cat "$work/format-length.txt"; exit 1; }
        done
        # Let Release inline ordinary helpers. Debug keeps the calls and
        # the pair temporary used by a match.
        dotnet build "$proj" -c Debug -p:Optimize=false -o "$work/debug-functions" -v quiet -nologo \
            > "$work/debug-functions.log" 2>&1 || { cat "$work/debug-functions.log"; exit 2; }
        dotnet "$work/tool/DotNetProve.dll" "$work/debug-functions/Specs.dll" --widths 32,64 --report text \
            > "$work/functions.txt" || { cat "$work/functions.txt"; exit 1; }
        for width in 32 64; do
            grep -Fq "ok   combined (nint $width): proved" "$work/functions.txt"
            grep -Fq "ok   inside (nint $width): fails, as it must: fails a Contract.Assert" "$work/functions.txt"
            grep -Fq "ok   eagerMap (nint $width): fails, as it must: divides by zero at Pipelines::divide " "$work/functions.txt"
            grep -Fq "ok   overflowInHelper (nint $width): fails, as it must: overflows (unchecked add, Int32) at InferredPurity::increment " "$work/functions.txt"
            grep -Fq "ok   overflowInCallback (nint $width): fails, as it must: overflows (unchecked add, Int32) at HigherOrder/overflowInCallback@" "$work/functions.txt"
            for spec in composedDamage damageBounds firstOrNone stopsAtFirst blocked \
                listScore arrayScore callbackScore readOnlyQuery capturedSnapshot arrayQuery; do
                grep -Fq "ok   $spec (nint $width): proved" "$work/functions.txt"
            done
            grep -Fq "ok   differentEffects (nint $width): skipped, as it must: fold requires a read-only accumulator function" "$work/functions.txt"
            grep -Fq "ok   wrongBlock (nint $width): fails, as it must: transition rule fails" "$work/functions.txt"
        done
        dotnet fsi --reference:"$work/debug-functions/Specs.dll" --exec "$dir/Runtime.fsx"
        echo "ok   F# Debug function and continuation tests"
    fi
    if [ "$name" = hierarchy-fsharp ]; then
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only Quote --report text > "$work/explicit.txt"
        test "$(grep -c 'Hierarchy.IPrice.Quote (nint' "$work/explicit.txt")" = 3
        echo "ok   --only finds explicit implementations by interface member"
    fi
    if [ "$name" = broken ]; then
        bash "$dir/boundaries.sh" "$work"
    fi
    if [ "$name" = broken-fsharp ]; then
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --report msbuild --widths 32,64 \
            > "$work/invariant-locations.txt" || code=$?
        [ "$code" = 1 ] || { cat "$work/invariant-locations.txt"; exit 1; }
        for width in 32 64; do
            for failure in '.ctor Range' '.ctor Gauge' 'set_Level Gauge'; do
                grep -E 'Records\.fs\([1-9][0-9]*,[1-9][0-9]*\): error PROVE001:' "$work/invariant-locations.txt" |
                    grep -F "PROVE001: ${failure% *} (nint $width): breaks the invariant of ${failure#* } " > /dev/null ||
                    { cat "$work/invariant-locations.txt"; exit 1; }
            done
        done
        echo "ok   generated F# constructors and setters report invariant source locations"
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only underLimit --replay \
            --report json > "$work/list-witness.json" || code=$?
        [ "$code" = 1 ] || { cat "$work/list-witness.json"; exit 1; }
        python3 - "$work/list-witness.json" <<'CHECK'
import json, sys
check, = json.load(open(sys.argv[1]))["checks"]
assert check["status"] == "refuted"
assert check["replays"] == ["replay #1 confirmed (returned false)"]
explanation, = check["explanations"]
assert explanation["testableSpec"]
person, = explanation["arguments"][0]["tree"]["items"]
name, incomes = person["items"]
assert name["value"] == "Ada"
assert [(i["value"], i["items"][0]["value"]) for i in incomes["items"]] == [
    ("ListExample/Income/Salary", "7000"), ("ListExample/Income/Freelancer", "3000.01")]
CHECK
        echo "ok   F# list counterexample and replay"
        for spec in sharedNames distinctNames literalName sharedArgument; do
            code=0
            dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only "$spec" --replay \
                --report json > "$work/$spec.json" || code=$?
            [ "$code" = 1 ] || { cat "$work/$spec.json"; exit 1; }
        done
        python3 - "$work" <<'CHECK'
import json, pathlib, sys
for spec in ("sharedNames", "distinctNames", "literalName", "sharedArgument"):
    check, = json.loads((pathlib.Path(sys.argv[1]) / (spec + ".json")).read_text())["checks"]
    assert check["status"] == "refuted" and check["replays"] == ["replay #1 confirmed (returned false)"], check
    explanation, = check["explanations"]
    assert not explanation["testableSpec"]
    if spec == "sharedArgument":
        continue  # Top-level strings aren't Unquote arguments.
    names = [p["items"][0] for p in explanation["arguments"][0]["tree"]["items"]]
    if spec == "literalName":
        assert names[0]["intern"]
    else:
        assert (names[0]["stringId"] == names[1]["stringId"]) == (spec == "sharedNames")
CHECK
        echo "ok   F# string identity across list records, literals and arguments"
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
    if [ "$name" = immutability ]; then
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only ArrayViewReplay --replay --report text \
            > "$work/view-replay.txt" || { cat "$work/view-replay.txt"; exit 1; }
        grep -Fq 'confirmed (ArgumentOutOfRangeException)' "$work/view-replay.txt" \
            || { cat "$work/view-replay.txt"; exit 1; }
        echo "ok   read-only array indexer replay"
    fi
    if [ "$name" = immutability-fsharp ]; then
        # List.find on an empty literal has no arguments to reconstruct.
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only findLiteralEmpty --replay --report text \
            > "$work/find-replay.txt" || { cat "$work/find-replay.txt"; exit 1; }
        grep -Fq 'confirmed (KeyNotFoundException)' "$work/find-replay.txt" \
            || { cat "$work/find-replay.txt"; exit 1; }
        echo "ok   F# record search replay"

        # Fourteen stores used to expand two indexed reads into 32,769
        # applications. Check the generated formulas independently of timing.
        mkdir "$work/list-queries"
        for spec in repeatedStores optionalStores; do
            TMPDIR="$work/list-queries" PROVE_KEEP=1 dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" \
                --only "$spec" --widths 64 --report text > "$work/stores.txt" 2>&1 \
                || { cat "$work/stores.txt"; exit 1; }
        done
        python3 - "$work/list-queries" <<'PYTHON'
from pathlib import Path
import sys
counts = [p.read_bytes().count(b"(listAt") for p in Path(sys.argv[1]).glob("*.smt2")]
if not counts or max(counts) > 32:
    sys.exit(f"Unexpected list field query expansion: {counts}")
PYTHON
        echo "ok   repeated list stores keep queries small"
    fi
    if [ "$name" = conversions ]; then
        for spec in WidenAfterAbs UnguardedAbs64; do
            dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only "$spec" --replay \
                > "$work/abs-replay.txt" || { cat "$work/abs-replay.txt"; exit 1; }
            grep -Fq "replay #1 confirmed (OverflowException)" "$work/abs-replay.txt" \
                || { cat "$work/abs-replay.txt"; exit 1; }
        done
        echo "ok   Math.Abs overflow replay for Int32 and Int64"
    fi
    if [ "$name" = replay ]; then
        bash "$dir/worker.sh" "$work"
    fi
done
if [ "$mode" != "--self" ]; then
    python3 "$root/tests/mutations.py" "$work/tool/DotNetProve.dll" "$work/self/DotNetProve.dll"
    python3 "$root/tests/mutation-records/check.py" "$work/tool/DotNetProve.dll"
    python3 "$root/tests/finite/check.py" "$work/tool/DotNetProve.dll"
    dotnet build "$root/tests/quantified-callers" -c Release -o "$work/quantified-callers" -v quiet
    code=0
    # Keep Unicode table expansion bounded in both the proof and the
    # optional return-case queries, even on a host with abundant memory.
    dotnet "$work/tool/DotNetProve.dll" "$work/quantified-callers/Specs.dll" --widths 32,64 --jobs 1 --solver-memory 256 \
        > "$work/promises.txt" || code=$?
    [ "$code" = 1 ] || { cat "$work/promises.txt"; exit 1; }
    for width in 32 64; do
        for method in code withoutHidden allPositive needsPromise; do
            grep -Fq "ok   $method (nint $width): proved" "$work/promises.txt" || { cat "$work/promises.txt"; exit 1; }
        done
        grep -Fq "FAIL tooStrong (nint $width): breaks its Ensures" "$work/promises.txt" || { cat "$work/promises.txt"; exit 1; }
    done
    echo "ok   optional and required quantified callee promises at both widths"
    dotnet build "$root/tests/result-cases" -c Release -o "$work/result-cases" -v quiet
    dotnet "$work/tool/DotNetProve.dll" "$work/result-cases/Specs.dll" --widths 32,64 --solver-memory 256 > "$work/cases.txt" || {
        cat "$work/cases.txt"
        exit 1
    }
    [ "$(grep -c '^WARN PROVE013:' "$work/cases.txt")" = 10 ]
    for width in 32 64; do
        for pair in quantified:Some readOrder:Ok accepted:Error absent:Some present:None; do
            grep -Fq "WARN PROVE013: ${pair%:*} (nint $width): never returns ${pair#*:}:" "$work/cases.txt"
        done
        for name in longPartial readList readStrings readXmlField correctOrder sometimes aliasChoice guardedAlias; do
            grep -Fq "ok   $name (nint $width): proved" "$work/cases.txt"
        done
    done
    echo "ok   returned cases, deterministic lists and captured predicates at both widths"
    python3 "$root/tests/concurrency-enumeration.py" "$work"
    python3 "$root/tests/inference-roundtrip.py" "$work"
    python3 "$root/tests/discovery.py" "$work"
    bash "$root/tests/discovery-budget.sh" "$work"
    python3 "$root/tests/workflow-exhaustive.py" "$work"
    python3 "$root/tests/workflow-soundness/check.py" "$work"
    python3 "$root/tests/workflow-discovery.py" "$work"
    python3 "$root/tests/workflow-report.py" "$work"
    dotnet build "$root/tests/rules-engine" -c Release -o "$work/replay-rules" -v quiet
    python3 "$root/tests/rules-engine.py" "$work"
    python3 "$root/tests/identity-histories.py" "$work"
    python3 "$root/tests/run-control/check.py" "$work"
    python3 "$root/examples/algorithms/Validation/test_reporting.py"
    dotnet build "$root/tests/search-calendar" -c Release -o "$work/search-calendar" -v quiet
    dotnet "$work/tool/DotNetProve.dll" "$work/search-calendar/Specs.dll" --widths 32,64 > "$work/search-calendar.txt" || {
        cat "$work/search-calendar.txt"
        exit 1
    }
    for method in AddKeepsTotal AddSorted; do
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$work/search-calendar/Specs.dll" --widths 32,64 --only "$method" \
            --require-unconditional > "$work/conditional-write.txt" || code=$?
        [ "$code" = 1 ]
        for width in 32 64; do
            grep -F "FAIL $method (nint $width): requires an unconditional proof" "$work/conditional-write.txt" | grep -q 'changes confined to the collection'
        done
    done
    collections=$(dotnet --list-runtimes | sed -n 's/^Microsoft\.NETCore\.App \(10\.[^ ]*\) \[\(.*\)\]$/\2\/\1/p' | tail -1)
    if [ -f "$collections/System.Collections.dll" ]; then
        dotnet "$work/tool/DotNetProve.dll" "$work/search-calendar/Specs.dll" --widths 32,64 \
            --only AddKeepsTotal --ref "$collections/System.Collections.dll" > "$work/linked-ref.txt"
        [ "$(grep -c 'changes confined to the collection' "$work/linked-ref.txt")" = 2 ]
    fi
    echo "ok   searches, calendar dates and conditional collection writes at both widths"
    python3 "$root/tests/framework-calls/check.py" "$work"
    python3 "$root/tests/collection-interfaces/check.py" "$work"
    python3 "$root/tests/collection-models/check.py" "$work"
    python3 "$root/tests/immutable-collections/check.py" "$work"
    python3 "$root/tests/immutable-models/check.py" "$work"
    bash "$root/tests/solver.sh" "$work"
    dotnet build "$root/tests/body-retry" -c Release -o "$work/body-retry" -v quiet
    python3 "$root/tests/body-retry/check.py" "$work/tool/DotNetProve.dll" "$work/body-retry/Specs.dll"
    python3 "$root/tests/assumptions.py" "$work"
    python3 "$root/tests/shims.py" "$work/tool/DotNetProve.dll"
    python3 "$root/tests/proof-coverage.py" "$work/tool/DotNetProve.dll"
    python3 "$root/tests/mcp.py" "$work/tool/DotNetProve.dll"
    bash "$root/tests/export.sh" "$work/tool/DotNetProve.dll"
    bash "$root/tests/examples.sh" "$work/tool/DotNetProve.dll"
fi
exit $status
