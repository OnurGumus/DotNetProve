'use strict';

const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { execFileSync } = require('node:child_process');

const temp = fs.mkdtempSync(path.join(os.tmpdir(), 'prove-vscode-'));
const nested = process.env.WORKTREE_TEST === '1';
const workspace = path.join(temp, nested ? '.Codex/worktrees/explicit checkout' : 'Workspace with spaces');
fs.mkdirSync(workspace, { recursive: true });
// An accidental scan would enqueue this project, attempt restore and report a CHECK warning.
const hidden = path.join(workspace, '.Codex', 'worktrees', 'duplicate');
fs.mkdirSync(hidden, { recursive: true });
fs.writeFileSync(path.join(hidden, 'Duplicate.csproj'), '<Project>CONTRACTS_FULL</Project>');
const flags = ['--user-data-dir', path.join(temp, 'profile'), '--extensions-dir', path.join(temp, 'extensions')];
const ionide = process.argv[3];
const discovery = process.env.DISCOVERY_TEST === '1';
if (discovery) {
    // Exercise the picker even on busy hosts. Budget expiry has separate coverage.
    fs.mkdirSync(path.join(workspace, '.vscode'));
    fs.writeFileSync(path.join(workspace, '.vscode', 'settings.json'), JSON.stringify({ 'dotnetProve.suggestBudget': 15000 }));
    fs.writeFileSync(path.join(workspace, 'Plain.csproj'), `<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><TargetFramework>net10.0</TargetFramework></PropertyGroup>
</Project>`);
    fs.writeFileSync(path.join(workspace, 'Plain.cs'), `public sealed class Plain {
    public int GetItem(int[] items, int index) => items[index];
    public static int Identity(int n) => n;
    public static int Read(Plain other, int d) => other.Number / d;
    public int Number;
}
`);
} else if (ionide) {
    fs.writeFileSync(path.join(workspace, 'Counter.fsproj'), `<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><TargetFramework>net10.0</TargetFramework></PropertyGroup>
  <ItemGroup><Compile Include="Counter.fs" /></ItemGroup>
</Project>`);
    fs.writeFileSync(path.join(workspace, 'Counter.fs'), `module Counter
open System.Diagnostics.Contracts
let next (n: int) =
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() > n)
    n + 1
`);
} else {
    const zero = process.env.ZERO_SDK_TEST === '1';
    fs.writeFileSync(path.join(workspace, 'Price.csproj'), `<Project Sdk="${zero ? 'ZeroCSharp.Sdk/0.22.0' : 'Microsoft.NET.Sdk'}">
  <PropertyGroup>
    ${zero ? '<OutputType>Library</OutputType><ZeroTarget>wasm</ZeroTarget>' : '<TargetFramework>net10.0</TargetFramework>'}
    <DefineConstants>$(DefineConstants);CUSTOM_SYMBOL</DefineConstants>
    <AssemblyName>DifferentName</AssemblyName>
  </PropertyGroup>
</Project>`);
    fs.writeFileSync(path.join(workspace, 'Pricing.cs'), `using System.Diagnostics.Contracts;
public static class Pricing
{
    public static int Half(int n)
    {
        Contract.Requires(n >= 0);
        Contract.Ensures(Contract.Result<int>() * 2 == n);
        return n / 2;
    }
}
#if !CUSTOM_SYMBOL
#error lost symbol
#endif
`);
}
if (nested) {
    fs.mkdirSync(path.join(workspace, 'src'));
    for (const file of ['Price.csproj', 'Pricing.cs'])
        fs.renameSync(path.join(workspace, file), path.join(workspace, 'src', file));
    for (let i = 0; i < 269; i++) {
        const dir = path.join(workspace, '.claude', 'worktrees', String(i));
        fs.mkdirSync(dir, { recursive: true });
        fs.copyFileSync(path.join(hidden, 'Duplicate.csproj'), path.join(dir, 'Duplicate.csproj'));
    }
}
const code = args => execFileSync('code', [...flags, ...args], { stdio: 'inherit', timeout: 180000 });
try {
    code(['--install-extension', path.resolve(process.argv[2])]);
    code(['--disable-workspace-trust', '--skip-welcome', '--skip-release-notes', '--new-window', '--wait',
        '--extensionTestsPath=' + path.join(__dirname, 'host.js'),
        '--extensionDevelopmentPath=' + path.join(__dirname, 'harness'),
        ...process.argv.slice(3).map(folder => '--extensionDevelopmentPath=' + path.resolve(folder)), workspace]);
    if (!nested && !discovery) console.log(fs.readFileSync(path.join(workspace, 'hover-times'), 'utf8'));
    console.log(fs.readFileSync(path.join(workspace, 'passed'), 'utf8'));
} catch (error) {
    if (fs.existsSync(path.join(workspace, 'failed'))) console.error(fs.readFileSync(path.join(workspace, 'failed'), 'utf8'));
    const logs = path.join(temp, 'profile', 'logs');
    for (const file of fs.readdirSync(logs, { recursive: true })) {
        if (/exthost\.log|DotNetProve.*\.log|F#\.log/.test(file)) console.error(fs.readFileSync(path.join(logs, file), 'utf8').slice(-2500));
    }
    throw error;
} finally {
    fs.rmSync(temp, { recursive: true, force: true });
}
