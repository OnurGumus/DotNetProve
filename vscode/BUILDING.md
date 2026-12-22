# Build a VSIX from source

From the repository root, with Node.js 22+ and the .NET SDK installed, run

```sh
scripts/fetch-z3.sh
cd vscode
npm ci
npm test
npm run package
```

The VSIX goes into `vscode/out/`. To package another host, pass a target, for example `npm run package -- linux-x64`. Supported targets are `darwin-arm64`, `darwin-x64`, `linux-arm64`, `linux-x64`, `win32-arm64` and `win32-x64`. See [DotNetProve](https://github.com/OnurGumus/DotNetProve) for platform requirements and proof limitations.

Packaging builds the portable MSBuild task in `worker/`. Only its DLL and launcher project ship alongside the prover. At runtime the project's SDK supplies MSBuild.

After packaging for the current machine, run `node --test test/build.js` for the real compiler and solver tests. On a Mac with the `code` command available, run `node test/smoke.js out/dotnetprove-0.1.32-darwin-arm64.vsix` with your VSIX filename to test installation, contract folding and squiggles in a disposable VS Code profile.

For the fresh F# project test, append the installed extension directories for Ionide, C# and the .NET Install Tool to the same command. Pass one version of each. The test checks that Ionide resolves `Contract` and DotNetProve keeps reporting violations while the code is folded.

Run `WORKTREE_TEST=1 node test/smoke.js out/dotnetprove-0.1.32-darwin-arm64.vsix` to check a project inside a directly opened worktree with 270 nested copies.

With .NET 11 and NuGet access to ZeroCSharp.Sdk 0.22.0, run `node --test test/zero.js` to check Zero apps and libraries. Run `ZERO_SDK_TEST=1 node test/smoke.js out/dotnetprove-0.1.32-darwin-arm64.vsix` for the Zero C# editor test.

## Marketplace release

1. Run `npm version X.Y.Z --no-git-tag-version` in `vscode/` and update the changelog. Commit the manifest and lockfile together.
2. From the repository root, run `vscode/release.sh --build` with Node 24, Python 3, the .NET 10 and 11 SDKs, `npm ci --prefix vscode --ignore-scripts` and `scripts/fetch-z3.sh`. This runs extension, CLI and Zero tests and checks the contents of the six platform packages. Run the editor checks above on the host VSIX.
3. With an authorized Azure CLI sign-in, run `vscode/release.sh --publish` to build, test, upload and verify all targets. Check validation separately with `vscode/release.sh --verify`. Do not reuse a version for changed code after an upload.

## Extension icon

The [256 × 256 PNG](icon.png) combines the universal quantifier with a check mark. The built-in image generation tool used the following prompt.

> Design a single original minimalist square VS Code extension icon for DotNetProve, a theorem prover for C# and F#. A large, unmistakable white mathematical FOR ALL symbol ∀ (an upside-down capital A with one crossbar) whose rising right stroke becomes a vivid mint-green check mark, reaching up toward the upper right corner. The check and universal quantifier form one bold, beautifully balanced geometric glyph. Thick even strokes with clean angled cuts, generous negative space, a high contrast flat vector look. Use an edge-to-edge deep ink indigo square background (#191638), full bleed, sharp square corners. Make the glyph large, optically centered with 14% safe margin. Must read at 32 pixels. No extra typography, words, letters, outlines, borders, shadows, texture, glow, mockups or gradients. Only the final symbol on the solid background, front on.
