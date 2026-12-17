#!/usr/bin/env bash
# Builds the tool and the spec projects in tests/ (and the examples in
# examples/), runs dotnet-prove on each and compares its report with
# <dir>.expected beside it: tests/<name>.expected, examples/<name>.expected
# (timings left out).
#
# Usage:  tests/run.sh [--update]   (--update rewrites the .expected files)
#         tests/run.sh --self       (only the prover's own contracts)
#         tests/run.sh --usage      (full suite with runtime caller checks)
# Needs:  the .NET 10 SDK (or newer) Python 3 and z3 on PATH, or in $Z3.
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
            echo "Reached $(cat "$DOTNETPROVE_USAGE_DIR"/*.hits | sort -u | awk 'END { print NR }') distinct production preconditions"
        fi
        rm -rf "$work"
        exit "$code"
    }
    trap usageResults EXIT
fi
dotnet build "$root/src/DotNetProve" "${toolBuild[@]}" > "$work/build.log" 2>&1 \
    || { cat "$work/build.log"; exit 2; }

status=0
# broken and broken-fsharp hold what must be reported: their expected
# reports have failures and exit 1.
# Both examples in the README must keep proving.
for name in self conversions array-limits no-escape no-escape-fsharp csharp fsharp immutability immutability-fsharp functions-fsharp hierarchy hierarchy-fsharp fsharp-purity printing zero reference broken broken-fsharp private-union erased diagnostics vacuity zero-vacuity vacuity-fsharp decisions decisions-fsharp histories histories-fsharp histories-unions histories-payload histories-records concurrency concurrency-fsharp equivalence equivalence-fsharp determinism determinism-fsharp inference inference-fsharp replay examples/bank examples/quicksort; do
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
    # Match the proof server's build, including the spec's own FSharp.Core.
    [ "$name" = immutability-fsharp ] && build+=(-p:CopyLocalLockFileAssemblies=true)
    out="$work/${name//\//_}"
    dotnet build "$proj" -o "$out" "${build[@]}" > "$work/build.log" 2>&1 \
        || { cat "$work/build.log"; exit 2; }
    code=0
    # diagnostics: every spec fails, each also as file(line,col): error.
    options=(--report text)
    [ "$name" = self ] && options=(--report json --widths 32,64)
    [ "$name" = fsharp-purity ] && options+=(--fsharp-purity)
    [ "$name" = conversions ] && options+=(--widths 16,32,64)
    [ "$name" = array-limits ] && options+=(--widths 32,64 --ref "$out/ArrayTypes.dll")
    [[ "$name" = zero || "$name" = immutability || "$name" = immutability-fsharp || "$name" = functions-fsharp || "$name" = hierarchy || "$name" = hierarchy-fsharp || "$name" = no-escape || "$name" = no-escape-fsharp ]] && options+=(--widths 32,64)
    [ "$name" = erased ] && options+=(--only TrustHiddenWriter --widths 32,64)
    case "$name" in
        diagnostics|vacuity|zero-vacuity|vacuity-fsharp|decisions|decisions-fsharp|histories|histories-fsharp|histories-unions|histories-payload|histories-records|equivalence|equivalence-fsharp|determinism|determinism-fsharp) options=(--report msbuild) ;;
        inference|inference-fsharp) options+=(--infer) ;;
    esac
    [ "$name" = replay ] && options+=(--replay)
    # Neighbour discovery intentionally skips reference assemblies.
    [ "$name" = reference ] && options+=(--ref "$out/RefTypes.dll")
    dotnet "$work/tool/DotNetProve.dll" "$out/$(basename "${proj%.*}").dll" "${options[@]}" > "$out.out" 2>&1 || code=$?
    if [ "$name" = self ]; then
        # Show the failed contracts instead of dumping the entire JSON report.
        mv "$out.out" "$out.json"
        python3 "$root/tests/self-coverage.py" "$out.json" > "$out.out"
        if [ "$code" != 0 ]; then
            echo "Self-proof process exited with status $code" >&2
            exit 1
        fi
    fi
    # The checkout's path as literal text, whatever characters it has.
    ROOT="$root/" perl -pe 's/ \[[0-9]+ ms\]$//; s/\Q$ENV{ROOT}\E//g' "$out.out" > "$out.txt"
    echo "exit $code" >> "$out.txt"
    if [ "$mode" = "--update" ]; then
        cp "$out.txt" "$dir.expected"
        echo "updated ${dir#"$root"/}.expected"
    elif diff -u "$dir.expected" "$out.txt"; then
        echo "ok   $name"
    else
        echo "FAIL $name"
        status=1
    fi
    if [ "$name" = zero ]; then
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
    fi
    if [ "$name" = self ]; then
        dotnet run --project "$dir" -c Release -- "$work/invalid.dll"
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$work/invalid.dll" --no-neighbours > "$work/invalid.txt" 2>&1 || code=$?
        if [ "$code" -ne 2 ] || ! grep -Eq '^Invalid IL: invalid 0x06[0-9a-f]{6} DecoderChecks/Sample::\.ctor\(Int32\)Void: truncated opcode at IL_' "$work/invalid.txt"; then
            cat "$work/invalid.txt"
            exit 1
        fi
        echo "ok   invalid IL identifies the constructor overload"
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$work/invalid.slot.dll" --no-neighbours > "$work/slot.txt" 2>&1 || code=$?
        if [ "$code" -ne 2 ] || ! grep -Eq '^Invalid IL: .*DecoderChecks/Sample::\.ctor\(Int32\)Void: invalid argument 2 at IL_0000' "$work/slot.txt"; then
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
            if [ "$code" -ne 2 ] || ! grep -Eq "^Invalid IL: .*SlotCases::$expected" "$work/slot.txt"; then
                cat "$work/slot.txt"
                exit 1
            fi
        done
        echo "ok   generic argument and local signature bounds"
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$work/invalid.loops.dll" --no-neighbours \
            --widths 32,64 --report text > "$work/loops.txt" || code=$?
        for width in 32 64; do
            if [ "$code" -ne 1 ] || ! grep -Fq "ok   Isolated (nint $width): proved" "$work/loops.txt"; then
                cat "$work/loops.txt"
                exit 1
            fi
            for spec in Read Store Address IntoLoad IntoBranch; do
                grep -Fq "FAIL $spec (nint $width): skipped: a loop condition must be read-only (Stloc_0 " "$work/loops.txt" \
                    || { cat "$work/loops.txt"; exit 1; }
            done
        done
        echo "ok   isolated loop condition temporaries"
        python3 "$root/tests/usage/compare.py" "$work"
        if [ "$mode" = "--self" ]; then break; fi
    fi
    if [ "$name" = no-escape ]; then
        code=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only Publish --widths 64 \
            --report msbuild > "$work/escape.txt" || code=$?
        if [ "$code" -ne 1 ] || ! grep -Eq 'Rows.cs\([0-9]+,[0-9]+\): error PROVE001: Publish .*possible arena escape through an instance field' "$work/escape.txt"; then
            cat "$work/escape.txt"
            exit 1
        fi
        echo "ok   arena escape source diagnostic"
        # Inference cannot model this signature. Its lifetime proof still applies.
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only Count --infer --widths 32,64 \
            --report text > "$work/escape-infer.txt" || { cat "$work/escape-infer.txt"; exit 1; }
        for width in 32 64; do
            grep -Fq "ok   Count (nint $width): proved" "$work/escape-infer.txt"
        done
        echo "ok   arena lifetime proof with inference enabled"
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
        narrow=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only Exceeds16BitPayload \
            --widths 16 --report text > "$work/narrow.txt" || narrow=$?
        if [ "$narrow" -ne 1 ] || ! grep -Fq "FAIL Exceeds16BitPayload (nint 16): makes an array too large for the target address space" "$work/narrow.txt"; then
            cat "$work/narrow.txt"
            exit 1
        fi
        echo "ok   16-bit array payload"
        narrow=0
        dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only Combined16BitPayload \
            --widths 16 --report text > "$work/narrow.txt" || narrow=$?
        if [ "$narrow" -ne 1 ] || ! grep -Fq "FAIL Combined16BitPayload (nint 16): keeps arrays live beyond the target address space" "$work/narrow.txt"; then
            cat "$work/narrow.txt"
            exit 1
        fi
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
        for spec in EmptyNullSpan ImplicitNullSpan AtSignedLimit NativeSpanCanBeLong CopyStringReferences; do
            dotnet "$work/tool/DotNetProve.dll" "$out/Specs.dll" --only "$spec" \
                --widths 16 --report text > "$work/length.txt" || { cat "$work/length.txt"; exit 1; }
            grep -Fq "ok   $spec (nint 16):" "$work/length.txt" || { cat "$work/length.txt"; exit 1; }
        done
        echo "ok   16-bit managed lengths"
    fi
    if [ "$name" = csharp ]; then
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
        for test in missing-flag wrong-length interface-storage invalid-packing \
                    inline-storage byref-storage direct-writer alias-writer; do
            spec=ConstantPredicateStops
            case "$test" in
                missing-flag) reason='invalid array initializer field' ;;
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
            for spec in overflowAfterMatch overflowAfterMiss stopBeforeOverflow; do
                grep -Fq "ok   $spec (nint $width): fails, as it must:" "$work/scans.txt" \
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
    if [ "$name" = functions-fsharp ]; then
        # Optimizations can remove a function call or the pair temporary
        # used by a match. Check both compiler shapes.
        dotnet build "$proj" -c Debug -p:Optimize=false -o "$work/debug-functions" -v quiet -nologo \
            > "$work/debug-functions.log" 2>&1 || { cat "$work/debug-functions.log"; exit 2; }
        dotnet "$work/tool/DotNetProve.dll" "$work/debug-functions/Specs.dll" --widths 32,64 --report text \
            > "$work/functions.txt" || { cat "$work/functions.txt"; exit 1; }
        for width in 32 64; do
            grep -Fq "ok   combined (nint $width): proved" "$work/functions.txt"
            grep -Fq "ok   inside (nint $width): fails, as it must: fails a Contract.Assert" "$work/functions.txt"
        done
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
    if [ "$name" = replay ]; then
        bash "$dir/worker.sh" "$work"
    fi
done
if [ "$mode" != "--self" ]; then
    python3 "$root/tests/concurrency-enumeration.py" "$work"
    python3 "$root/tests/inference-roundtrip.py" "$work"
    python3 "$root/tests/discovery.py" "$work"
    bash "$root/tests/discovery-budget.sh" "$work"
    python3 "$root/tests/workflow-discovery.py" "$work"
    python3 "$root/tests/identity-histories.py" "$work"
    bash "$root/tests/solver.sh" "$work"
    python3 "$root/tests/shims.py" "$work/tool/DotNetProve.dll"
    python3 "$root/tests/mcp.py" "$work/tool/DotNetProve.dll"
    bash "$root/tests/export.sh" "$work/tool/DotNetProve.dll"
fi
exit $status
