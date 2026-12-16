#!/usr/bin/env bash
# Compare the same proof with and without an isolated worker failure.
set -euo pipefail
work=$1
check_worker() {
    local mode=$1 spec=$2 expected=$3 message=$4 normal=0 replay=0 pid
    local command=(dotnet "$work/tool/DotNetProve.dll" "$work/replay/Specs.dll" --only "$spec" --report msbuild)
    export DOTNETPROVE_TEST_WORKER_PID="$work/$mode.pid"

    "${command[@]}" > "$work/normal" 2>&1 || normal=$?
    if [ -e "$DOTNETPROVE_TEST_WORKER_PID" ]; then
        echo "FAIL $spec executed without --replay"
        exit 1
    fi
    "${command[@]}" --replay > "$work/observed" 2>&1 || replay=$?
    pid=$(cat "$DOTNETPROVE_TEST_WORKER_PID")
    if kill -0 "$pid" 2>/dev/null; then
        echo "FAIL $spec worker $pid is still running"
        exit 1
    fi
    if [ "$normal" != "$expected" ] || [ "$replay" != "$normal" ] ||
        ! grep -Fxq "       replay #1 $message" "$work/observed"; then
        echo "FAIL $spec exit codes $normal and $replay"
        cat "$work/normal" "$work/observed"
        exit 1
    fi
    diff -u <(sed -E 's/ \[[0-9]+ ms\]$//' "$work/normal") \
            <(sed -E '/^       replay #1 /d; s/ \[[0-9]+ ms\]$//' "$work/observed")
    echo "ok   replay worker $mode"
}
check_worker timeout SignedZero 1 'inconclusive (worker timed out)'
check_worker exit Rounding 0 'inconclusive (worker failed)'
check_worker mismatch Rounding 0 'mismatch (expected returned false, observed TypeInitializationException)'
