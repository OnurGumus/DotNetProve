#!/usr/bin/env bash
set -euo pipefail
work=$1
tool="$work/tool/DotNetProve.dll"
unset PROVE_KEEP DOTNETPROVE_CACHE_FILE

# The first question can stall even during the interactive handshake.
# Discovery must keep the unverified fallback and never publish a partial
# response as proof. Test both interactive and file-based wrappers.
mkdir -p "$work/solver/slow"
cat > "$work/solver/slow/z3" <<'SH'
#!/usr/bin/env bash
if [ "$1" = -in ]; then
    read -r greeting
    echo ready
fi
printf '#0\nunsat\n'
exec sleep 5
SH
chmod +x "$work/solver/slow/z3"
cp "$work/solver/slow/z3" "$work/solver/slow/file"
for solver in z3 file; do
    dotnet "$tool" "$work/discovery/Discovery.dll" --only GetItem --suggest --suggest-budget 150 \
        --z3 "$work/solver/slow/$solver" --report text > "$work/solver/budget"
    grep -q 'Incomplete' "$work/solver/budget"
    grep -q 'Suggested  Contract.Requires(index >= 0 && index < items.Length)' "$work/solver/budget"
    if grep -q '  Proved  ' "$work/solver/budget"; then exit 1; fi
done
echo "ok   discovery cancels stalled solvers without accepting partial answers"
