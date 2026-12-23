#!/usr/bin/env bash
# Fetches the z3 binary for every platform the tool packs, into z3/<rid>/,
# from the z3-solver wheels on PyPI (their Linux builds need an older glibc
# than the GitHub release's: 2.27 on x64, 2.38 on arm64). Windows' z3.exe
# gets the Visual C++ runtime DLLs the wheel ships beside libz3.dll.
#
# Usage:  scripts/fetch-z3.sh [--host]   (needs python3 with pip, and unzip)
# Env:    Z3_VERSION  the z3-solver version (default below)
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
version=${Z3_VERSION:-5.5.0.0}
host=
if [[ $# == 1 && $1 == --host ]]; then
    host=$(dotnet msbuild "$root/src/DotNetProve/DotNetProve.csproj" -nologo -getProperty:NETCoreSdkRuntimeIdentifier)
    if [[ -z "$host" ]]; then echo "Cannot determine the SDK host platform" >&2; exit 1; fi
elif [[ $# != 0 ]]; then
    echo "Usage: $0 [--host]" >&2
    exit 2
fi
fetched=false
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

fetch() {  # rid wheel-platform
    local rid=$1 platform=$2 dest="$root/z3/$1"
    if [[ -n "$host" && "$host" != "$rid" ]]; then return; fi
    fetched=true
    python3 -m pip download -q --disable-pip-version-check "z3-solver==$version" --platform "$platform" --only-binary=:all: --no-deps -d "$work/$rid"
    local wheel
    wheel=$(ls "$work/$rid"/*.whl)
    rm -rf "$dest"
    mkdir -p "$dest"
    unzip -q -j -o "$wheel" "z3_solver-$version.data/data/bin/*" -d "$dest"
    case $rid in
        win-*) unzip -q -j -o "$wheel" 'z3/lib/msvcp140*.dll' 'z3/lib/vcruntime140*.dll' 'z3/lib/vcomp140.dll' -d "$dest" ;;
        *) chmod +x "$dest/z3" ;;
    esac
    cp "$work/LICENSE.txt" "$dest/z3-LICENSE.txt"
    echo "z3/$rid: $(ls "$dest" | tr '\n' ' ')"
}

# z3's MIT licence, from the release the wheels are built from (5.5.0.0 -> z3-5.5.0).
tag="z3-${version%.*}"
curl -fsSL "https://raw.githubusercontent.com/Z3Prover/z3/$tag/LICENSE.txt" -o "$work/LICENSE.txt"

fetch osx-arm64 macosx_13_0_arm64
fetch osx-x64 macosx_13_0_x86_64
fetch linux-x64 manylinux_2_27_x86_64
fetch linux-arm64 manylinux_2_38_aarch64
fetch win-x64 win_amd64
fetch win-arm64 win_arm64
if [[ "$fetched" == false ]]; then
    echo "No bundled Z3 for $host. Set Z3 or install z3 on PATH." >&2
    exit 1
fi
