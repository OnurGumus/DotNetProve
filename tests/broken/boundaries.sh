#!/usr/bin/env bash
# Starting from the consumer alone must also find the invalid producer.
set -euo pipefail
work=$1
check_dependency() {
    local spec=$1 why=$2 code=0 width
    dotnet "$work/tool/DotNetProve.dll" "$work/broken/Specs.dll" --only "$spec" \
        --widths 32,64 --report text > "$work/boundary.txt" || code=$?
    for width in 32 64; do
        if [ "$code" -ne 1 ] ||
            ! grep -Fq "FAIL $spec (nint $width): relies on" "$work/boundary.txt" ||
            ! grep -Fq "(nint $width): $why" "$work/boundary.txt"; then
            echo "FAIL --only $spec at width $width"
            cat "$work/boundary.txt"
            exit 1
        fi
    done
    echo "ok   --only $spec"
}
check_dependency AlwaysReady 'leaves non-null field MissingField::Label null'
check_dependency NonNegative 'breaks the invariant of captured DeferredCounter'
check_dependency TrustFieldReturn 'the Reading it returns breaks its invariant'
check_dependency AfterResume 'skipped: a state machine that may change captured IteratorCounter'
check_dependency DirectValid 'breaks the invariant of DirectCounter'
check_dependency HeldValid 'skipped: a complex closure that may change an object with an invariant'
check_dependency MixedValid 'skipped: a complex closure that may change an object with an invariant'
check_dependency ArrayValid 'skipped: a complex closure that may change an object with an invariant'
check_dependency GenericValid 'skipped: a complex closure that may change an object with an invariant'
check_dependency DelegateValid 'breaks the invariant of DelegateCounter'
check_dependency ErasedValid 'skipped: a complex closure that may change an object with an invariant'
check_dependency NullableValid 'uses a field of null'
check_dependency CircularReady 'leaves non-null field CircularField::Label null before calling CircularField::Read'
