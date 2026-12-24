#!/usr/bin/env bash
# tests/zero-regions/check.sh /path/to/sdk/feed/ZeroCSharp.Sdk.<version>.nupkg
# Use the actual post-rewrite IL and the matching library from that SDK.
# The local feed must also contain the compiler package for this host.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
package=${1:?Pass the path to the ZeroCSharp.Sdk package}
test -f "$package"
feed=$(cd "$(dirname "$package")" && pwd)
version=${package##*/}
version=${version#ZeroCSharp.Sdk.}
version=${version%.nupkg}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
dotnet build "$here/../../src/DotNetProve" -c Release -o "$work/tool" -v quiet
for lang in cs fs; do
    mkdir "$work/$lang"
    cd "$work/$lang"
    cp "$here/Specs.$lang" .
    cat > NuGet.Config <<END
<configuration><packageSources><clear/><add key="zero" value="$feed"/></packageSources></configuration>
END
    cat > "Specs.${lang}proj" <<END
<Project Sdk="ZeroCSharp.Sdk/$version">
  <PropertyGroup>
    <OutputType>Exe</OutputType>
    <ZeroExceptionHandling>true</ZeroExceptionHandling>
  </PropertyGroup>
  <ItemGroup Condition="'$lang' == 'fs'">
    <Compile Include="Specs.fs" />
  </ItemGroup>
</Project>
END
    dotnet build -c Release -v quiet
    bin/Release/zero03/Specs
    ref=$(dotnet msbuild -getProperty:ZeroRefDir -p:Configuration=Release)
    assembly=(obj/Release/zero03/*/reflection/Specs.dll)
    test "${#assembly[@]}" = 1
    for core in ref wasm arm c64 llp64; do
        case $core in
            ref)   dir=$ref; widths=32,64 ;;
            llp64) dir=$ref/../native/$core; widths=64 ;;
            *)     dir=$ref/../native/$core; widths=32 ;;
        esac
        echo "== $lang $core"
        dotnet "$work/tool/DotNetProve.dll" "${assembly[0]}" --no-neighbours \
            --corelib "$dir/System.Private.CoreLib.dll" --ref "$ref/BflatLib.dll" \
            --widths "$widths" --budget 5000 | tee results
        for width in ${widths//,/ }; do
            if [ "$lang" = cs ]; then
                good="BoundsHandler WriteBeforeThrow NestedFinally Handled PublicRun MethodGroupInside LambdaInside ManyBranches CorrelatedWrite"
                bad="WrongIndex LostWrite WrongFinally WrongRethrow WrongMergedWrite"
                grep -Fq "ok   Escapes (nint $width): fails, as it must: throws System.IndexOutOfRangeException" results
                grep -Fq "ok   AddressTaken (nint $width): skipped, as it must: aliased Zero exception frame field" results
            else
                good=typedHandler
                bad=wrongHandler
            fi
            for name in $good; do
                grep -Fq "ok   $name (nint $width): proved" results
            done
            for name in $bad; do
                grep -Fq "ok   $name (nint $width): fails, as it must: returns false" results
            done
        done
    done
    if [ "$lang" = cs ]; then
        # Keep the real Run call. Either layer swallowing its result must
        # leave the property open, even when the other layer is unchanged.
        for method in ProtectRegion Recover; do
            mkdir "$method"
            dotnet fsi --reference:"$ref/../tools/zero-bitcode/Mono.Cecil.dll" --exec \
                "$here/DiscardResult.fsx" "$ref/BflatLib.dll" "$method/BflatLib.dll" "$method"
            code=0
            dotnet "$work/tool/DotNetProve.dll" "${assembly[0]}" --no-neighbours \
                --corelib "$ref/System.Private.CoreLib.dll" --ref "$method/BflatLib.dll" \
                --widths 32,64 --only WriteBeforeThrow > "$method/results" || code=$?
            test "$code" = 1
            for width in 32 64; do
                grep -Fq "FAIL WriteBeforeThrow (nint $width): skipped: unrecognized Zero exception callback Catch::ProtectRegion" "$method/results"
            done
            echo "ok   rejected changed $method at both widths"
        done
    fi
done
bash "$here/cleanup/check.sh" "$work"
