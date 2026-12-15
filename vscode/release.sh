#!/usr/bin/env bash
# From a checkout with npm ci in vscode/ and scripts/fetch-z3.sh completed.
# Default is read-only. Publish only the exact six files for this version.
#   vscode/release.sh --verify    check the public Marketplace catalog
#   vscode/release.sh --build     test and package without uploading
#   vscode/release.sh --publish   build, test and publish with Azure CLI sign-in
#   vscode/release.sh --oidc      publish the tested workflow artifacts
# For a new version, bump vscode/package.json and its lockfile together first.
set -euo pipefail
cd "$(dirname "$0")"
vsce=./node_modules/.bin/vsce
version=$(node -p 'require("./package.json").version')
targets=(linux-x64 linux-arm64 win32-x64 win32-arm64 darwin-x64 darwin-arm64)

verify() {
    "$vsce" show novian.dotnetprove --json | node -e '
        const [version, ...targets] = process.argv.slice(1);
        const listing = JSON.parse(require("node:fs").readFileSync(0, "utf8"));
        // The catalog can list all uploads as soon as the first one passes.
        // Check GalleryInterfaces.ExtensionVersionFlags.Validated per target.
        const live = listing.versions.filter(v => v.version === version && (v.flags & 1))
            .map(v => v.targetPlatform);
        const missing = targets.filter(t => !live.includes(t));
        console.log("novian.dotnetprove", version, "validated on", live.join(", ") || "no platforms");
        if (missing.length) {
            console.error("Awaiting Marketplace validation or upload for", missing.join(", "));
            process.exitCode = 1;
        }
    ' "$version" "${targets[@]}"
}

case "${1:-}" in
    ''|--verify) verify; exit 0 ;;
    --build) ;;
    --publish) auth=--azure-credential ;;
    --oidc)
        [[ "${GITHUB_ACTIONS:-}" == true && "${GITHUB_EVENT_NAME:-}" == release ]] || exit 2
        auth=--oidc ;;
    *) echo "Usage: $0 [--verify | --build | --publish | --oidc]" >&2; exit 2 ;;
esac

node -e '
    const {name, publisher, version} = require("./package.json");
    const lock = require("./package-lock.json");
    if (name !== "dotnetprove" || publisher !== "novian" || !/^\d+\.\d+\.\d+$/.test(version)
        || version !== lock.version || version !== lock.packages[""].version)
        throw Error("Check the extension identity and version in package.json and package-lock.json");
'
if [[ "${GITHUB_EVENT_NAME:-}" == release && "${GITHUB_REF:-}" != "refs/tags/ext-$version" ]]; then
    echo "Expected release tag ext-$version" >&2
    exit 2
fi

host=$(node -p 'process.platform + "-" + process.arch')
if [[ "$1" != --oidc ]]; then
    npm test
    node package.js "$host"
    python3 ../tests/mcp.py "$PWD/tool/DotNetProve.dll"
    Z3="$PWD/tool/z3/z3" bash ../tests/run.sh
    node --test test/build.js test/zero.js
fi
packages=()
for target in "${targets[@]}"; do
    if [[ "$1" != --oidc && "$target" != "$host" ]]; then node package.js "$target"; fi
    packages+=("out/dotnetprove-$version-$target.vsix")
done
python3 test/packages.py "$version" "${packages[@]}"
if [[ "$1" == --build ]]; then exit 0; fi
"$vsce" publish "$auth" --skip-duplicate --packagePath "${packages[@]}"
for attempt in {1..30}; do
    if verify; then exit 0; fi
    sleep 20
done
verify
