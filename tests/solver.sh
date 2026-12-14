#!/usr/bin/env bash
# Exercise the actual Z3 protocol and compare diagnostics across worker counts.
set -euo pipefail
work=$1
tool="$work/tool/DotNetProve.dll"
export REAL_Z3="${Z3:-$(command -v z3)}"
export LOG="$work/solver.log"
: > "$LOG"
unset PROVE_KEEP
mkdir -p "$work/solver"
cat > "$work/solver/z3" <<'SH'
#!/usr/bin/env bash
set -eu
if [ "$1" = -in ]; then
    echo interactive >> "$LOG"
    if [ -n "${TRACE_INPUT:-}" ]; then
        tee "$TRACE_INPUT" | "$REAL_Z3" "$@"
        exit 0
    fi
    if [ -n "${DIAGNOSTIC:-}" ]; then
        read -r greeting
        echo ready
        while read -r line; do
            if [ "$line" = '(echo "DOTNETPROVE_END")' ]; then
                # No newline or EOF. A line-based stderr handler cannot see
                # this warning before the worker accepts the bogus proof.
                printf '%*s' "$DIAGNOSTIC" warning >&2
                printf '#0\nunsat\nDOTNETPROVE_END\n'
            fi
        done
        exit 0
    fi
    if [ "${BREAK_PIPE:-}" = 1 ]; then
        # A plausible answer followed by EOF without the end marker.
        read -r greeting
        [ "$greeting" = '(echo "ready")' ]
        echo ready
        printf '#0\nunsat\n'
        exit 0
    fi
else
    echo file >> "$LOG"
fi
exec "$REAL_Z3" "$@"
SH
chmod +x "$work/solver/z3"

run() {
    local code=0
    dotnet "$tool" "$work/diagnostics/Specs.dll" --report msbuild "$@" > "$work/solver.out" || code=$?
    [ "$code" = 1 ] || { cat "$work/solver.out"; exit 1; }
    sed -E 's/ \[[0-9]+ ms\]$//' "$work/solver.out"
}

run --jobs 1 --z3 "$work/solver/z3" > "$work/serial"
[ "$(cat "$LOG")" = interactive ]
run --jobs 4 > "$work/parallel"
diff -u "$work/serial" "$work/parallel"
BREAK_PIPE=1 run --jobs 1 --z3 "$work/solver/z3" --only Wrong > "$work/interrupted"
grep -q 'error PROVE001: Wrong' "$work/interrupted"
grep -q '^file$' "$LOG"

# The file retry must find the genuine counterexample even if stderr
# never completed a line or the solver filled its entire diagnostic pipe.
for size in 7 262144; do
    DIAGNOSTIC=$size run --jobs 1 --z3 "$work/solver/z3" --only Wrong > "$work/dirty"
    grep -q 'returns false at D::Wrong' "$work/dirty"
done

# These scalar scripts are identical across widths. Only the proof can
# hit the worker cache. The counterexample must be obtained twice.
TRACE_INPUT="$work/proved.smt2" dotnet "$tool" "$work/csharp/Specs.dll" \
    --only ClampInRange --jobs 1 --widths 32,64 --z3 "$work/solver/z3" > "$work/clamp"
[ "$(grep -c '^ok   ClampInRange' "$work/clamp")" = 2 ]
[ "$(grep -c '^(reset)' "$work/proved.smt2")" = 1 ]
TRACE_INPUT="$work/refuted.smt2" run --jobs 1 --widths 32,64 --z3 "$work/solver/z3" --only Wrong > "$work/wrong"
[ "$(grep -c '^FAIL Wrong' "$work/wrong")" = 2 ]
[ "$(grep -c '^(reset)' "$work/refuted.smt2")" = 2 ]

# Force a single undecided answer in an otherwise complete quantified batch.
# Confirm that the retry keeps its original ID and uses the remaining time.
cat > "$work/solver/retry" <<'SH'
#!/usr/bin/env bash
set -eu
if grep -Fq '(set-option :timeout 5000)' "$1" && grep -Fq '(forall' "$1"; then
    "$REAL_Z3" "$1" > "$LOG.out" || [ "$?" = 1 ]
    awk -v dest="$LOG.id" '/^#/ {id=$0} /^unsat$/ && !changed {print id > dest; print "unknown"; changed=1; next} {print}' "$LOG.out"
    exit 0
elif grep -Fq '(set-option :timeout 7000)' "$1"; then
    [ "$(grep -c '(check-sat)' "$1")" = 1 ]
    grep -Fq "(echo \"$(cat "$LOG.id")\")" "$1"
    echo retry >> "$LOG"
    if [ "${UNDECIDED:-}" = 1 ]; then
        printf '%s\nunknown\n' "$(cat "$LOG.id")"
        exit 0
    fi
fi
exec "$REAL_Z3" "$@"
SH
chmod +x "$work/solver/retry"
cmd=(dotnet "$tool" "$work/csharp/Specs.dll" --z3 "$work/solver/retry" --only MinWrong --timeout 12)
"${cmd[@]}" > "$work/retried"
grep -q 'fails, as it must' "$work/retried"
code=0
UNDECIDED=1 "${cmd[@]}" > "$work/unknown" || code=$?
[ "$code" = 1 ]
grep -q 'z3 says unknown' "$work/unknown"
[ "$(grep -c '^retry$' "$LOG")" = 2 ]
echo "ok   solver workers, interrupted output and isolated retries"

# The universal checks pass, but the solver cannot find row witnesses.
# An unknown answer is neither proof of reachability nor a dead row.
cat > "$work/solver/rows" <<'SH'
#!/usr/bin/env bash
set -eu
if grep -Fq '(get-value' "$1"; then exec "$REAL_Z3" "$@"; fi
sed -n 's/^(echo "\(#[0-9]*\)")$/\1/p' "$1" | while read -r id; do
    printf '%s\nunknown\n' "$id"
done
SH
chmod +x "$work/solver/rows"
code=0
dotnet "$tool" "$work/decisions/Specs.dll" --only Approval --report msbuild \
    --z3 "$work/solver/rows" > "$work/row-unknown" || code=$?
[ "$code" = 1 ] && [ "$(grep -c 'error PROVE009:' "$work/row-unknown")" = 3 ] \
    || { cat "$work/row-unknown"; exit 1; }
echo "ok   unknown decision rule reachability"

# A successful property check at the initial state alone cannot justify
# a result about histories. Fail closed if the successor query stalls.
cat > "$work/solver/history" <<'SH'
#!/usr/bin/env bash
set -eu
if grep -Fq '(assert (not (or (and (= machineAfter' "$1"; then
    printf '#0\nunknown\n'
    exit 0
fi
exec "$REAL_Z3" "$@"
SH
chmod +x "$work/solver/history"
code=0
dotnet "$tool" "$work/histories/Specs.dll" --only UnpaidShipment --report msbuild \
    --z3 "$work/solver/history" > "$work/history-unknown" || code=$?
[ "$code" = 1 ] && grep -q 'skipped: z3 could not establish state machine reachability' "$work/history-unknown" \
    || { cat "$work/history-unknown"; exit 1; }
echo "ok   unknown state machine reachability"

# Concrete representatives alone cannot establish the symbolic claim.
cat > "$work/solver/identity" <<'SH'
#!/usr/bin/env bash
set -eu
if grep -Fq '; symbolic identity coverage' "$1"; then
    printf '#0\nunknown\n'
    exit 0
fi
exec "$REAL_Z3" "$@"
SH
chmod +x "$work/solver/identity"
code=0
dotnet "$tool" "$work/histories-identities/Specs.dll" --only separation --report msbuild \
    --z3 "$work/solver/identity" > "$work/identity-unknown" || code=$?
[ "$code" = 1 ] && grep -q 'skipped: z3 could not establish symbolic identity coverage' "$work/identity-unknown" \
    || { cat "$work/identity-unknown"; exit 1; }
dotnet "$tool" "$work/histories-identities/Specs.dll" --only apply --suggest --suggest-budget 15000 \
    --z3 "$work/solver/identity" > "$work/identity-discovery"
grep -q 'Incomplete .*symbolic identity coverage' "$work/identity-discovery"
if grep -Eq '  (Invariant|Witness|Workflow)  ' "$work/identity-discovery"; then exit 1; fi
echo "ok   unknown symbolic identity coverage"

# A partial workflow graph would make an outgoing edge appear impossible.
cat > "$work/solver/partial" <<'SH'
#!/usr/bin/env bash
set -eu
if grep -Fq '(assert (not (or (= machineAfter machineState) (and' "$1"; then
    printf '#0\nunknown\n'
    exit 0
fi
exec "$REAL_Z3" "$@"
SH
chmod +x "$work/solver/partial"
dotnet "$tool" "$work/histories/Specs.dll" --only Apply --suggest --suggest-budget 5000 \
    --z3 "$work/solver/partial" > "$work/partial-graph"
grep -q 'Incomplete .*z3 could not establish state machine reachability' "$work/partial-graph"
if grep -Eq '  (Invariant|Witness|Workflow)  ' "$work/partial-graph"; then exit 1; fi
echo "ok   no workflow claims from a partial graph"
