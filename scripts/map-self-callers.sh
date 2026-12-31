#!/usr/bin/env bash
# From a clean pair of builds, report which Release methods reference helpers
# with no direct checked caller. Keep build output out of the CSV on stdout.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )) || [[ $# == 1 && -z ${1:-} ]]; then
    echo "Usage: $0 [Type::Method]" >&2
    exit 2
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

dotnet build src/DotNetProve -c Release -v:q -o "$work/tool" >&2
dotnet build src/DotNetProve -c Release -v:q -p:SelfProof=true \
    --artifacts-path "$work/build" -o "$work/self" >&2
dotnet build tests/self -c Release -v:q -o "$work/runtime" >&2

python3 scripts/scan-self-contracts.py "$work/tool/DotNetProve.dll" "$work/self/DotNetProve.dll" "$@" > "$work/report.json"
dotnet "$work/runtime/Runtime.dll" --references "$work/tool/DotNetProve.dll" "$work/report.json"
