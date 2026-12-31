#!/usr/bin/env bash
# Exercise the actual Z3 protocol and compare diagnostics across worker counts.
set -euo pipefail
work=$1
tool="$work/tool/DotNetProve.dll"
export REAL_Z3="${Z3:-$(command -v z3)}"
export LOG="$work/solver.log"
: > "$LOG"
unset PROVE_KEEP DOTNETPROVE_CACHE_FILE BATCH BATCH_ANSWER
mkdir -p "$work/solver"
cat > "$work/solver/z3" <<'SH'
#!/usr/bin/env bash
set -eu
if [ "$1" = -in ]; then
    echo interactive >> "$LOG"
    if [ -n "${BATCH:-}" ]; then
        # Return two answers, preserving the interactive framing.
        while IFS= read -r line; do
            case "$line" in
                '(echo "ready")') echo ready ;;
                '(echo "DOTNETPROVE_END")')
                    echo batch >> "$LOG"
                    if [ "$BATCH" = refuted-unknown ]; then
                        printf '#0\nsat\n((in_n #x00000000))\n#1\nunknown\nDOTNETPROVE_END\n'
                        continue
                    fi
                    printf '#0\nunsat\n'
                    case "$BATCH" in
                        partial) ;;
                        unknown) printf '#1\nunknown\n' ;;
                        mixed) printf '#1\nsat\n((in_x #x00000000))\n' ;;
                        extra) printf '#1\nunsat\n#2\nunsat\n' ;;
                        unanimous) printf '#1\nunsat\n' ;;
                    esac
                    echo DOTNETPROVE_END ;;
            esac
        done
        exit 0
    fi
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

# The first pass may discharge all the caller's checks together. Keep
# individual checks as the fallback if this optional query exhausts Z3.
cat > "$work/solver/combined" <<'SH'
#!/usr/bin/env bash
set -eu
if grep -q '^(assert (or (and .* (not .* (and .* (not ' "$1"; then
    echo combined >> "$LOG"
    echo '(error "out of memory")'
    exit 101
fi
exec "$REAL_Z3" "$@"
SH
chmod +x "$work/solver/combined"
PROVE_KEEP=1 TMPDIR="$work/solver" dotnet "$tool" "$work/quantified-callers/Specs.dll" --only code \
    --z3 "$work/solver/combined" > "$work/combined.out" 2>&1 || { cat "$work/combined.out"; exit 1; }
grep -q '^combined$' "$LOG"
grep -q '^ok   code .*proved' "$work/combined.out"

# The file retry must find the genuine counterexample even if stderr
# never completed a line or the solver filled its entire diagnostic pipe.
for size in 7 262144; do
    DIAGNOSTIC=$size run --jobs 1 --z3 "$work/solver/z3" --only Wrong > "$work/dirty"
    grep -q 'returns false at D::Wrong' "$work/dirty"
done

# Keep the file name first for existing wrappers, and pass the cap in both
# modes. An out-of-memory error must invalidate even a complete-looking reply.
cat > "$work/solver/memory" <<'SH'
#!/usr/bin/env bash
set -eu
echo "$@" >> "$LOG"
printf '#0\nunsat\n(error "out of memory")\n'
SH
chmod +x "$work/solver/memory"
: > "$LOG"
run --only Wrong --solver-memory 128 --z3 "$work/solver/memory" > "$work/memory.out"
grep -Fq 'out of memory (--solver-memory 128 MB per process)' "$work/memory.out"
grep -Eq '\.smt2 -memory:128$' "$LOG"
: > "$LOG"
run --only Wrong --z3 "$work/solver/memory" > "$work/memory.out"
grep -Eq '\.smt2 -memory:[1-9][0-9]*$' "$LOG"
# Z3 cannot even start solving with 1 MB. Exercise the real interactive launch.
run --only Wrong --solver-memory 1 > "$work/memory.out"
grep -Fq 'out of memory (--solver-memory 1 MB per process)' "$work/memory.out"
code=0
dotnet "$tool" "$work/diagnostics/Specs.dll" --solver-memory 0 > "$work/memory.out" 2>&1 || code=$?
[ "$code" = 2 ] && grep -Fq -- '--solver-memory needs a positive' "$work/memory.out" || exit 1
python3 - "$work" "$tool" <<'PY'
import json, subprocess, sys
from pathlib import Path
work, tool = Path(sys.argv[1]), sys.argv[2]
for width in (32, 64):
    def limited(project, method, *args, expected_exit=0):
        report = subprocess.run(['dotnet', tool, work / project / 'Specs.dll', *args, '--only', method,
                                 '--widths', str(width), '--solver-memory', '1', '--report', 'json'],
                                text=True, capture_output=True)
        assert report.returncode == expected_exit, report
        return json.loads(report.stdout)
    check, = limited('diagnostics', 'Wrong', expected_exit=1)['checks']
    assert check['status'] == 'unknown' and 'out of memory' in check['message'], check
    # The constant is safe without Z3. Failure of the optional suggestion
    # query must leave that verdict intact and publish no suggestion.
    check, = limited('inference', 'Fixed', '--infer')['checks']
    assert check['status'] == 'proved' and check['suggestions'] is None, check
    method, = limited('histories', 'Apply', '--suggest', '--suggest-budget', '5000')['discovery']['methods']
    assert any(a['level'] == 'Incomplete' and 'out of memory' in a['text'] for a in method['advice']), method
    assert not any(a['level'] in ('Workflow', 'Invariant', 'Witness') for a in method['advice']), method
PY
echo "ok   solver memory limits and exhausted processes"

# Comparing queue schedules used to exhaust even a 499 MB solver.
dotnet "$tool" "$work/csharp/Specs.dll" --only SamePendingCount --widths 32,64 --solver-memory 256 > "$work/schedules.txt" || {
    cat "$work/schedules.txt"
    exit 1
}
for width in 32 64; do
    grep -Fq "ok   SamePendingCount (nint $width): proved" "$work/schedules.txt"
done
echo "ok   queue schedule comparison within 256 MB per solver"

# Only the original record coverage query can establish an unmodelled
# record. A weakened retry can rule out the missing case, never confirm it.
cat > "$work/solver/record" <<'SH'
#!/usr/bin/env bash
set -eu
if grep -Fxq '; F# record coverage' "$1"; then
    echo "${FIRST:-unknown}"
elif grep -Fxq '; F# record coverage retry' "$1"; then
    echo retry >> "$LOG"
    if [ "$RETRY" != real ]; then echo "$RETRY"; exit; fi
    exec "$REAL_Z3" "$@"
else
    exec "$REAL_Z3" "$@"
fi
SH
chmod +x "$work/solver/record"
: > "$LOG"
python3 - "$work" "$tool" <<'PY'
import json, os, subprocess, sys
from pathlib import Path
work, tool = Path(sys.argv[1]), sys.argv[2]
for first, retry, status in [('unknown', 'real', 'proved'), ('unknown', 'unknown', 'unknown'),
                              ('unknown', 'sat', 'unknown'), ('sat', 'real', 'skipped')]:
    result = subprocess.run(['dotnet', tool, work / 'result-cases/Specs.dll', '--only', 'matchedRecord',
                             '--z3', work / 'solver/record', '--report', 'json', '--widths', '32,64'],
                            text=True, capture_output=True, env=dict(os.environ, FIRST=first, RETRY=retry))
    rows = json.loads(result.stdout)['checks']
    assert result.returncode == int(status != 'proved') and len(rows) == 2, result
    for row in rows:
        assert row['status'] == status, row
        if status == 'unknown':
            assert 'could not decide F# record coverage' in row['message'] and 'unmodelled' not in row['message'], row
        if status == 'skipped':
            assert 'unmodelled F# record' in row['message'], row
PY
grep -qx retry "$LOG"
echo "ok   record coverage distinguishes missing records from an undecided query"

# A split summary can rule out an entry but cannot witness it. An unused
# split must not restrict the failing inputs of another obligation.
python3 - "$work/vacuity/Specs.dll" "$tool" <<'PY'
import json, subprocess, sys
assembly, tool = sys.argv[1:]
def check(*args):
    result = subprocess.run(['dotnet', tool, assembly, '--widths', '32,64', '--report', 'json', *args],
                            capture_output=True, text=True)
    assert result.returncode == 1, result
    return json.loads(result.stdout)
checks = {(row['method'], row['width']): row for row in check()['checks']}
edits = check('--mutate', '--only', 'FixedParts', '--budget', '30000')
assert not edits['partial'] and not edits['errors'], edits
for width in (32, 64):
    for name in ('ImpossibleSplit', 'DifferentCounts', 'DifferentParts'):
        row = checks[name, width]
        assert row['status'] == 'error' and 'contradictory preconditions' in row['message'], row
    for name in ('ReachableSplit', 'KeptBeforeSplit'):
        assert checks[name, width]['status'] == 'proved', checks[name, width]
    for name in ('UnsampledSplit', 'RemovedSeparator', 'RemovedBeforeSplit', 'NestedSplit'):
        row = checks[name, width]
        assert row['status'] == 'skipped' and 'whether the preconditions admit any input' in row['message'], row
    for name, text in [('BeforeSplit', 'X'), ('UnrelatedSplit', 'Z'), ('DiscardedPart', 'Z')]:
        row = checks[name, width]
        assert row['status'] == 'refuted' and f's = "{text}"' in row['message'], row
    rows = [row for row in edits['mutations'] if row['width'] == width]
    assert len(rows) == 5 and all(row['status'] == 'survived' and 's = "X.Y"' in row['message'] for row in rows), rows
PY
echo "ok   split preconditions, independent failures and fixed-input mutations"

# An otherwise plausible proof must not survive a contradictory answer,
# a misplaced diagnostic, an unexpected ID, or an unexplained exit code.
cat > "$work/solver/malformed" <<'WRAPPER'
#!/usr/bin/env bash
set -eu
echo called >> "$LOG"
printf '#0\nunsat\n'
case "$MODE" in
    error) echo '  (error "rejected assertion")' ;;
    stderr) echo 'unexpected diagnostic' >&2 ;;
    unknown-id) printf '#99444\nsat\n' ;;
    duplicate) printf '#0\nunsat\n' ;;
    conflict) echo sat ;;
    exit) exit 1 ;;
esac
WRAPPER
chmod +x "$work/solver/malformed"
for mode in error stderr unknown-id duplicate conflict exit; do
    : > "$LOG"
    for attempt in 1 2; do
        DOTNETPROVE_CACHE_FILE="$work/$mode.cache" MODE=$mode run --only Wrong \
            --z3 "$work/solver/malformed" > "$work/malformed"
        grep -q 'FAIL Wrong .*z3 failed' "$work/malformed"
    done
    [ "$(grep -c '^called$' "$LOG")" = 2 ]
done
echo "ok   malformed solver replies rejected and never cached"

# A model must be present for a requested witness and exactly one list
# must be returned. A real Z3 diagnostic after unsat is allowed in file mode.
cat > "$work/solver/model" <<'WRAPPER'
#!/usr/bin/env bash
set -eu
if ! grep -Fq '(get-value' "$1"; then exec "$REAL_Z3" "$@"; fi
case "$MODE" in
    incomplete) printf '#0\nsat\n((x #x00000000)\n' ;;
    absent-unknown) printf '#0\nunknown\n(error "line 5 column 14: model is not available")\n'; exit 1 ;;
    nested-diagnostic) printf '#0\nsat\n((x #x00000000)\n(error "line 5 column 14: model is not available")\n)\n' ;;
    multiline) printf '#0\nsat\n((in_a\n#x7fffffff))\n' ;;
    binary) printf '#0\nsat\n((in_a\n#b01111111111111111111111111111111))\n' ;;
    nested-id) printf '#0\nsat\n((x #x00000000)\n#1\n)\n' ;;
    nested-answer) printf '#0\nsat\n((x #x00000000)\nunsat\n)\n' ;;
    unsupported) printf '#0\nsat\n((x #x00000000)\nunsupported\n)\n' ;;
    trailing) printf '#0\nsat\n((x #x00000000)) ((y #x00000000))\n' ;;
    missing) printf '#0\nsat\n' ;;
    misplaced) printf '#0\nsat\n(error "line 5 column 14: model is not available")\n' ;;
    crlf)
        "$REAL_Z3" "$1" > "$LOG.model" || [ "$?" = 1 ]
        grep -q 'model is not available' "$LOG.model"
        awk '{sub(/\r$/, ""); printf "%s\r\n", $0}' "$LOG.model"
        exit 1 ;;
esac
WRAPPER
chmod +x "$work/solver/model"
for mode in incomplete nested-diagnostic nested-id nested-answer unsupported trailing missing misplaced; do
    MODE=$mode run --only Wrong --widths 32,64 --z3 "$work/solver/model" > "$work/invalid-model"
    for width in 32 64; do
        grep -q "FAIL Wrong (nint $width): z3 failed" "$work/invalid-model"
    done
    if grep -q ' when ' "$work/invalid-model"; then exit 1; fi
done
for mode in multiline binary; do
    MODE=$mode run --only Wrong --widths 32,64 --z3 "$work/solver/model" > "$work/valid-witness"
    for width in 32 64; do
        grep -q "FAIL Wrong (nint $width): returns false at D::Wrong when a = 2147483647" "$work/valid-witness"
    done
done
MODE=absent-unknown run --only Wrong --widths 32,64 --z3 "$work/solver/model" > "$work/unknown-model"
for width in 32 64; do
    grep -q "FAIL Wrong (nint $width): could not decide .*Z3 returned unknown" "$work/unknown-model"
done
MODE=crlf dotnet "$tool" "$work/csharp/Specs.dll" --only ClampInRange \
    --z3 "$work/solver/model" > "$work/valid-model"
grep -q '^ok   ClampInRange' "$work/valid-model"
echo "ok   model framing and CRLF file-mode diagnostics"

# These scalar scripts are identical across widths. Only the proof can
# hit the worker cache. The counterexample must be obtained twice.
TRACE_INPUT="$work/proved.smt2" dotnet "$tool" "$work/csharp/Specs.dll" \
    --only ClampInRange --jobs 1 --widths 32,64 --z3 "$work/solver/z3" > "$work/clamp"
[ "$(grep -c '^ok   ClampInRange' "$work/clamp")" = 2 ]
[ "$(grep -c '^(reset)' "$work/proved.smt2")" = 1 ]
TRACE_INPUT="$work/refuted.smt2" run --jobs 1 --widths 32,64 --z3 "$work/solver/z3" --only Wrong > "$work/wrong"
[ "$(grep -c '^FAIL Wrong' "$work/wrong")" = 2 ]
[ "$(grep -c '^(reset)' "$work/refuted.smt2")" = 2 ]

# Warm the disk cache with a real proof. A different script at the same
# width must still find the counterexample, including on a second run.
cache_dir=$(mktemp -d "$work/cache.XXXXXX")
for attempt in 1 2; do
    DOTNETPROVE_CACHE_FILE="$cache_dir/wrong" dotnet "$tool" "$work/csharp/Specs.dll" \
        --only ClampInRange --widths 64 --jobs 1 > "$work/warm" 2> "$work/warm.log"
    grep -q '^ok   ClampInRange' "$work/warm"
done
grep -q 'reused 1 of 1 solver requests' "$work/warm.log"
for attempt in 1 2; do
    DOTNETPROVE_CACHE_FILE="$cache_dir/wrong" run --jobs 1 --widths 64 --only Wrong > "$work/wrong"
    grep -q 'returns false at D::Wrong when a = 2147483647' "$work/wrong"
done

# Identical scripts in one worker exercise memory reuse. Separate processes
# at the same width exercise disk reuse. A hit synthesizes all-unsat answers.
check_batch() {
    local code=0
    BATCH=$1 dotnet "$tool" "$work/csharp/Specs.dll" --only ClampInRange --jobs 1 \
        --widths "$2" --z3 "$work/solver/z3" > "$work/batch.out" || code=$?
    [ "$code" = "$3" ] && [ "$(grep -c "$4" "$work/batch.out")" = "$5" ] \
        || { cat "$work/batch.out"; exit 1; }
}
for batch in partial unknown mixed extra unanimous; do
    code=1
    calls=2
    case "$batch" in
        partial) message='z3 failed: 1 of 2 answered' ;;
        unknown) message='could not decide .*Z3 returned unknown' ;;
        mixed) message='returns false .* when x = 0' ;;
        extra) message='unexpected solver output: #2' ;;
        unanimous) message='^ok   ClampInRange'; code=0; calls=1 ;;
    esac
    : > "$LOG"
    check_batch "$batch" 32,64 "$code" "$message" 2
    [ "$(grep -c '^batch$' "$LOG")" = "$calls" ]
    : > "$LOG"
    for attempt in 1 2; do
        DOTNETPROVE_CACHE_FILE="$cache_dir/$batch" check_batch "$batch" 64 "$code" "$message" 1
    done
    [ "$(grep -c '^batch$' "$LOG")" = "$calls" ]
done
echo "ok   only complete unanimous proofs reused in memory and on disk"

# A genuine counterexample cannot settle the unanswered obligation beside it,
# even if the user omitted a reason or both failure descriptions match.
BATCH=refuted-unknown DOTNETPROVE_EDITOR=1 python3 - "$work" "$tool" <<'PY'
import json, subprocess, sys
from pathlib import Path
work, tool = Path(sys.argv[1]), sys.argv[2]
for method in ("BothReasons", "EitherFailure"):
    cmd = ["dotnet", tool, work / "oracle" / "Oracle.dll", "--only", method, "--widths", "32,64",
           "--z3", work / "solver/z3", "--report"]
    report = subprocess.run([*cmd, "json"], text=True, capture_output=True)
    editor = subprocess.run([*cmd, "msbuild"], text=True, capture_output=True)
    assert report.returncode == editor.returncode == 1, (report, editor)
    rows = json.loads(report.stdout)["checks"]
    assert sorted(r["width"] for r in rows) == [32, 64], rows
    for r in rows:
        assert r["expectedFailure"] and not r["expectationMet"] and r["status"] == "unknown", r
        assert [p["answer"] for p in r["problems"]] == ["sat", "unknown"], r
    badges = [json.loads(line.removeprefix("PROVE_EDITOR ")) for line in editor.stdout.splitlines()
              if line.startswith("PROVE_EDITOR ")]
    assert sorted(b["width"] for b in badges) == [32, 64], badges
    assert all(not b["ok"] and not b["proved"] for b in badges), badges
print("ok   expected counterexamples cannot hide unknown solver answers")
PY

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
grep -q 'could not decide .*Z3 returned unknown' "$work/unknown"
grep -Fq 'Try increasing --timeout (currently 12 s per query).' "$work/unknown"
[ "$(grep -c '^retry$' "$LOG")" = 2 ]
echo "ok   solver workers, interrupted output and isolated retries"

# A missing answer must not accuse either a caller or its callee of a violation.
cat > "$work/solver/unanswered" <<'SH'
#!/usr/bin/env bash
sed -n 's/^(echo "\(#[0-9]*\)")$/\1/p' "$1" | while read -r id; do printf '%s\nunknown\n' "$id"; done
SH
chmod +x "$work/solver/unanswered"
mkdir -p "$work/unanswered"
code=0
TMPDIR="$work/unanswered" PROVE_KEEP=1 dotnet "$tool" "$work/csharp/Specs.dll" --only Overdraw \
    --timeout 2 --z3 "$work/solver/unanswered" --report json > "$work/unanswered.json" 2> "$work/unanswered.log" || code=$?
[ "$code" = 1 ]
python3 - "$work/unanswered.json" <<'PYTHON'
import json, sys
checks = {row["method"]: row for row in json.load(open(sys.argv[1]))["checks"]}
for name, reason in (("Overdraw", "the Requires of Account::Withdraw"), ("Withdraw", "its Ensures")):
    row = checks[name]
    assert row["status"] == "unknown" and not row["expectationMet"], row
    messages = [p["message"] for p in row["problems"]]
    assert any(m.startswith("could not decide " + reason) for m in messages), row
    assert all("breaks " not in m and "currently 2 s per query" in m for m in messages), row
PYTHON
echo "ok   unknown answers distinguish undecided preconditions and postconditions from refutations"

# Drive both quantified paths through the CLI. Make just #1 unknown in
# the selected batch and record every timeout sent for that kind of query.
cat > "$work/solver/budget" <<'SH'
#!/usr/bin/env bash
set -eu
if grep -q '^; budget ' "$1"; then
    kind=coverage
    answer=sat
else
    kind=obligation
    answer=unsat
fi
ids=$(sed -n 's/^(echo "\(#[0-9]*\)")$/\1/p' "$1")
if [ "$kind" = "$TARGET" ]; then
    timeout=$(sed -n 's/^(set-option :timeout \([0-9]*\))$/\1/p' "$1")
    if [ "$(echo "$ids" | wc -l)" -gt 1 ]; then
        echo "$ids" | grep -qx '#1'
        echo "batch $timeout" >> "$LOG"
    else
        echo "$ids $timeout" >> "$LOG"
    fi
fi
for id in $ids; do
    if [ "$kind" = "$TARGET" ] && [ "$id" = '#1' ] && [ "$ids" != "$id" ]; then
        printf '%s\n%s\n' "$id" "${BATCH_ANSWER:-unknown}"
    else
        printf '%s\n%s\n' "$id" "$answer"
    fi
done
SH
chmod +x "$work/solver/budget"
check_retry() {
    local code=0
    : > "$LOG"
    TARGET=$1 dotnet "$tool" "$work/csharp/Specs.dll" --only Min --timeout "$2" \
        --z3 "$work/solver/budget" > "$work/budget.out" || code=$?
    printf '%s\n' "batch $3" > "$work/budget.expected"
    if [ -n "${4:-}" ]; then echo "#1 $4" >> "$work/budget.expected"; fi
    diff -u "$work/budget.expected" "$LOG"
    if [ "$1" = obligation ] && [ -z "${4:-}" ]; then
        [ "$code" = 1 ] && grep -q 'could not decide .*Z3 returned unknown' "$work/budget.out"
        if [ "$2" = 0 ]; then
            ! grep -q -- '--timeout' "$work/budget.out" || exit 1
        else
            grep -Fq "Try increasing --timeout (currently $2 s per query)." "$work/budget.out"
        fi
    else
        [ "$code" = 0 ] && grep -q '^ok   Min ' "$work/budget.out"
    fi
}
# CLI seconds, first pass in milliseconds, optional retry in milliseconds.
check_retry obligation 0 0
check_retry obligation 5 5000
check_retry obligation 6 5000 1000
check_retry obligation 2147483647 5000 2147483647
check_retry coverage 0 0
check_retry coverage 1 1000
check_retry coverage 2 1000 1000
check_retry coverage 12 1000 11000
check_retry coverage 2147483647 1000 2147482647
echo "ok   quantified retry cutoffs, unlimited time and remaining milliseconds"

# In readXmlField, #0 is entry and #1/#2 are optional return cases.
# Leave the first pass inconclusive so only entry needs a long retry.
# Record the trace without ever exhausting real memory.
cat > "$work/solver/returns" <<'SH'
#!/usr/bin/env bash
set -eu
if [ "$1" = -in ]; then exit 1; fi
if ! grep -q '^; budget ' "$1"; then exec "$REAL_Z3" "$@"; fi
awk -v destination="$LOG" '
    /^\(set-option :timeout / { ms = $3 + 0 }
    /^\(echo "#/ {
        id = substr($2, 2, length($2) - 3)
        print id, ms >> destination
        print id
        print (id == "#0" && (ms == 0 || ms > 1000) ? "sat" : "unknown")
    }
' "$1"
SH
chmod +x "$work/solver/returns"
for seconds in 12 0; do
    : > "$LOG"
    dotnet "$tool" "$work/result-cases/Specs.dll" --only readXmlField --widths 64 \
        --timeout "$seconds" --z3 "$work/solver/returns" > "$work/returns.out"
    grep -q '^ok   readXmlField .*proved' "$work/returns.out"
    if grep -q PROVE013 "$work/returns.out"; then cat "$work/returns.out"; exit 1; fi
    entry=1000
    if [ "$seconds" = 0 ]; then entry=0; fi
    printf '%s\n' '#0 150' '#1 150' '#2 150' "#0 $entry" '#1 1000' '#2 1000' > "$work/returns.expected"
    if [ "$seconds" = 12 ]; then echo '#0 10850' >> "$work/returns.expected"; fi
    diff -u "$work/returns.expected" "$LOG"
done
# In quantified, entry and the None case share a predicate. Entry must
# still get the retry, even though a return case alone would not.
: > "$LOG"
dotnet "$tool" "$work/result-cases/Specs.dll" --only quantified --widths 64 \
    --timeout 12 --z3 "$work/solver/returns" > "$work/returns.out"
grep -q '^ok   quantified .*proved' "$work/returns.out"
printf '%s\n' '#0 1000' '#0 11000' > "$work/returns.expected"
diff -u "$work/returns.expected" "$LOG"
echo "ok   unknown return cases leave the proof intact without a long retry"

# A prefix table needs a witness for the recurrence. Make the sample
# inconclusive for #1 and check that the unrestricted query still runs.
check_prefix_budget() {
    : > "$LOG"
    TARGET=coverage dotnet "$tool" "$work/csharp/Specs.dll" --only MinimumDiscount --timeout "$1" \
        --z3 "$work/solver/budget" > "$work/prefix-budget.out"
    grep -q '^ok   MinimumDiscount ' "$work/prefix-budget.out"
    printf '%s\n' "batch $2" "#1 $3" > "$work/prefix-budget.expected"
    diff -u "$work/prefix-budget.expected" "$LOG"
}
check_prefix_budget 1 150 850
check_prefix_budget 12 1000 1000
echo "ok   prefix table probes leave time for an unrestricted retry"

# Partition has enough quantified predicates to start with local instances.
# An all-unsat answer finishes the proof on that pass. Check the actual
# timeout sent to the solver, including a user budget below the local cap.
check_local_budget() {
    : > "$LOG"
    TARGET=obligation BATCH_ANSWER=unsat dotnet "$tool" "$work/csharp/Specs.dll" \
        --only Partition --timeout "$1" --z3 "$work/solver/budget" > "$work/local-budget.out"
    grep -q '^ok   Partition ' "$work/local-budget.out"
    [ "$(cat "$LOG")" = "batch $2" ] || { cat "$LOG"; exit 1; }
}
check_local_budget 0 0
check_local_budget 1 1000
check_local_budget 12 5000
echo "ok   local solver pass respects the user timeout and five-second cap"

# An unanswered obligation and a malformed response have different JSON
# verdicts. Neither may yield a successful editor badge.
TARGET=obligation MODE=error DOTNETPROVE_EDITOR=1 python3 - "$work" "$tool" <<'PY'
import json, subprocess, sys
from pathlib import Path
work, tool = Path(sys.argv[1]), sys.argv[2]
for project, method, solver, status in [
    ("csharp", "Min", "budget", "unknown"),
    ("diagnostics", "Wrong", "malformed", "error"),
]:
    cmd = ["dotnet", tool, work / project / "Specs.dll", "--only", method,
           "--timeout", "5", "--z3", work / "solver" / solver, "--report"]
    report = subprocess.run([*cmd, "json"], text=True, capture_output=True)
    editor = subprocess.run([*cmd, "msbuild"], text=True, capture_output=True)
    assert report.returncode == editor.returncode == 1, (report, editor)
    check, = json.loads(report.stdout)["checks"]
    badge, = [json.loads(line.removeprefix("PROVE_EDITOR ")) for line in editor.stdout.splitlines()
              if line.startswith("PROVE_EDITOR ")]
    assert check["status"] == status and not check["expectationMet"], check
    assert badge["name"] == method and not badge["ok"] and not badge["proved"], badge
print("ok   unknown and malformed solver responses in JSON and editor output")
PY

# Coverage requires unanimous sat. Keep the timeout at one second so an
# unknown answer cannot trigger a second call within the same run.
for answer in unknown sat; do
    : > "$LOG"
    for attempt in 1 2; do
        DOTNETPROVE_CACHE_FILE="$cache_dir/coverage-$answer" TARGET=coverage BATCH_ANSWER=$answer \
            dotnet "$tool" "$work/csharp/Specs.dll" --only Min --timeout 1 \
            --z3 "$work/solver/budget" > "$work/coverage-cache.out"
    done
    calls=2
    if [ "$answer" = sat ]; then calls=1; fi
    [ "$(grep -c '^batch 1000$' "$LOG")" = "$calls" ]
done
echo "ok   only unanimous coverage witnesses reused on disk"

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

# With a real solver, n > 10 makes n != 0 redundant. Without an entry
# witness we cannot even establish that the method admits any input.
code=0
dotnet "$tool" "$work/vacuity/Specs.dll" --only Redundant --widths 32,64 --report msbuild \
    --z3 "$work/solver/rows" > "$work/entry-unknown" || code=$?
[ "$code" = 1 ] && ! grep -Eq 'PROVE00[45]:' "$work/entry-unknown" \
    || { cat "$work/entry-unknown"; exit 1; }
for width in 32 64; do
    grep -Fq "error PROVE007: Redundant (nint $width)" "$work/entry-unknown" \
        || { cat "$work/entry-unknown"; exit 1; }
done
echo "ok   unknown precondition reachability at both widths"

# Each guard admits exactly one of the two alias arrangements. Hide only
# one kind of coverage answer, leaving the property checks with real Z3.
cat > "$work/solver/aliases" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
if [ "$1" = -in ] || ! grep -q '^; budget ' "$1"; then exec "$REAL_Z3" "$@"; fi
"$REAL_Z3" "$@" | sed "s/^$HIDE\$/unknown/"
SH
chmod +x "$work/solver/aliases"
for spec in SameArray SameOrDistinct; do
    for hide in sat unsat; do
        code=0
        HIDE=$hide dotnet "$tool" "$work/vacuity/Specs.dll" --only "$spec" --widths 32,64 \
            --report msbuild --z3 "$work/solver/aliases" > "$work/aliases" || code=$?
        for width in 32 64; do
            if [ "$hide" = sat ]; then
                # One impossible arrangement and one unknown cannot prove a contradiction.
                [ "$code" = 1 ] && grep -Fq "error PROVE007: $spec (nint $width)" "$work/aliases" \
                    || { cat "$work/aliases"; exit 1; }
            else
                # One witness still suffices when the other arrangement is unknown.
                [ "$code" = 0 ] && grep -Fq "ok   $spec (nint $width): proved" "$work/aliases" \
                    || { cat "$work/aliases"; exit 1; }
            fi
        done
    done
done
echo "ok   mixed alias reachability in both orders at both widths"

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

# A path to something that can't run ends the check with one clear error. The
# JSON report is still a whole document.
printf 'not a program' > "$work/solver/unrunnable"
chmod +x "$work/solver/unrunnable"
code=0
dotnet "$tool" "$work/diagnostics/Specs.dll" --report json --z3 "$work/solver/unrunnable" \
    > "$work/solver.json" 2> "$work/solver.err" || code=$?
[ "$code" = 2 ]
grep -q "can't be run" "$work/solver.err"
python3 - "$work/solver.json" <<'PY'
import json, sys
report = json.load(open(sys.argv[1]))
assert not report['expectationsMet'] and "can't be run" in report['error'], report
PY
echo "ok   an unrunnable solver ends with one error and a whole JSON report"
