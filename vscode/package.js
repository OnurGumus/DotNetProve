'use strict';

const fs = require('node:fs');
const path = require('node:path');
const { execFileSync } = require('node:child_process');
const { version } = require('./package.json');

const target = process.argv[2] || process.platform + '-' + process.arch;
if (!/^(darwin|linux|win32)-(arm64|x64)$/.test(target)) throw new Error('Unsupported target ' + target);
const rid = target.replace('darwin', 'osx').replace('win32', 'win');
const z3 = path.resolve(__dirname, '../z3', rid);
if (!fs.existsSync(path.join(z3, rid.startsWith('win-') ? 'z3.exe' : 'z3'))) {
    throw new Error('Run scripts/fetch-z3.sh before packaging.');
}

const out = path.join(__dirname, 'out');
const tool = path.join(__dirname, 'tool');
const run = (exe, args) => execFileSync(exe, args, { cwd: __dirname, stdio: 'inherit' });

// Start clean so stale dependencies cannot enter a later VSIX.
fs.rmSync(tool, { recursive: true, force: true });
run('dotnet', ['build', 'worker/ProofBuild.csproj', '-c', 'Release', '--artifacts-path', out,
    '-o', tool, '-p:DebugType=None']);
fs.copyFileSync(path.join(__dirname, 'worker/ProofBuild.proj'), path.join(tool, 'ProofBuild.proj'));

// Build without the host solver. Only the target platform's files belong in the VSIX.
run('dotnet', ['build', '../src/DotNetProve', '-c', 'Release', '--artifacts-path', out,
    '-o', tool, '-p:UseAppHost=false', '-p:RuntimeIdentifiers=', '-p:Z3Rid=any', '-p:DebugType=None', '-p:SatelliteResourceLanguages=en']);
fs.cpSync(z3, path.join(tool, 'z3'), { recursive: true });
fs.copyFileSync(path.join(__dirname, '../LICENSE'), path.join(__dirname, 'LICENSE'));
run(process.execPath, [require.resolve('@vscode/vsce/vsce'), 'package', '--no-dependencies',
    '--target', target, '--out', path.join(out, 'dotnetprove-' + version + '-' + target + '.vsix')]);
