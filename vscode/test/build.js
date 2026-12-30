// Integration checks using the bundled CLI and solver after npm run package.
'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs/promises');
const os = require('node:os');
const path = require('node:path');
const { checkProject, clearProofCache } = require('../check');
const { BuildWorker } = require('../dotnet');

const extension = path.resolve(__dirname, '..');
async function fixture(t) {
    const dir = await fs.mkdtemp(path.join(os.tmpdir(), 'prove build '));
    t.after(() => fs.rm(dir, { recursive: true, force: true }));
    const cache = path.join(dir, 'cache');
    const worker = new BuildWorker();
    t.after(() => worker.dispose());
    const restores = [];
    const check = (project, options = {}) => checkProject({
        project, extension, cache, worker, signal: AbortSignal.timeout(60000), timeout: 5,
        log: line => {
            if (line.startsWith('Restoring missing project assets')) restores.push(line);
            if (/error (?!PROVE)/i.test(line)) t.diagnostic(line);
        },
        ...options
    });
    return { dir, check, restores, cache, worker };
}

test('real C# and F# PDBs report every expected violation', async t => {
    const { check } = await fixture(t);
    const report = await fs.readFile(path.resolve(extension, '../tests/diagnostics.expected'), 'utf8');
    const fsharp = await fs.readFile(path.resolve(extension, '../tests/broken-fsharp.expected'), 'utf8');
    for (const [project, count] of [
        ['diagnostics/Specs.csproj', report.match(/: error PROVE001:/g).length],
        ['broken-fsharp/Specs.fsproj', fsharp.match(/^FAIL /gm).length]
    ]) {
        const file = path.resolve(extension, '../tests', project);
        const { issues } = await check(file, { restoreMissingAssets: false });
        assert.equal(issues.length, count);
        // Generated F# methods can lack sequence points, including static
        // constructors relying on unproved startup code. Keep real violations on source.
        for (const d of issues) {
            assert.equal(d.code, 'PROVE001');
            if (d.file === file) {
                assert.ok(d.warning && d.line === 0);
                assert.ok(d.message.includes('skipped:') ||
                    /^\.cctor \(nint \d+\): relies on the contract of <StartupCode\$/.test(d.message), d.message);
            } else {
                assert.ok(d.line > 0 && /\.[cf]s$/.test(d.file));
            }
        }
        if (project.endsWith('.fsproj')) {
            const expected = fsharp.split(/\r?\n/).filter(line => line.startsWith('FAIL '));
            assert.deepEqual(issues.map(d => d.message), expected.map(line => line.slice(5)));
        }
    }
});

test('F# contracts work without editing the project, including both target frameworks', async t => {
    const { dir, check, restores } = await fixture(t);
    const project = path.join(dir, 'Demo.fsproj');
    const source = path.join(dir, 'Demo.fs');
    await fs.writeFile(project, `<Project Sdk="Microsoft.NET.Sdk">
        <PropertyGroup><TargetFrameworks>net10.0;netstandard2.1</TargetFrameworks></PropertyGroup>
        <ItemGroup><Compile Include="Demo.fs" /></ItemGroup>
    </Project>`);
    await fs.writeFile(source, `module Demo
open System.Diagnostics.Contracts
let half (n: int) =
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() * 2 = n)
    printf "checking"
    printfn "%A" n
    n / 2
`);
    const { issues, counts, methods } = await check(project);
    assert.deepEqual(counts, { failed: 2 });
    assert.deepEqual(new Set(methods.map(m => m.target)), new Set(['net10.0', 'netstandard2.1']));
    assert.ok(methods.every(m => m.file === source && m.name === 'half' && m.ms >= 0));
    for (const { explanations: [path] } of methods) {
        assert.match(path.input, /^n = 1 /);
        assert.ok(path.steps.some(s => s.detail === '1 / 2 = 0'));
        assert.ok(path.steps.some(s => s.detail === 'result = 0'));
        assert.equal(path.steps.at(-1).kind, 'Ensures');
    }
    assert.equal(issues.length, 2);
    for (const issue of issues) {
        assert.equal(issue.file, source);
        assert.match(issue.message, /breaks its Ensures/);
        assert.equal(issue.line, 4);
        assert.equal(issue.warning, false);
    }
    assert.deepEqual((await fs.readdir(dir)).sort(), ['Demo.fs', 'Demo.fsproj', 'cache', 'obj']);
    const assets = path.join(dir, 'obj', 'project.assets.json');
    const data = JSON.parse(await fs.readFile(assets, 'utf8'));
    assert.ok(Object.keys(data.libraries).some(lib => lib.startsWith('FSharp.Core/')));
    assert.equal(restores.length, 1);
    await fs.appendFile(source, '\n// second save\n');
    const second = await check(project);
    assert.equal(second.timing.mode, 'warm');
    assert.deepEqual(second.issues, issues);
    assert.equal(restores.length, 1);
    await fs.unlink(assets);
    await check(project);
    assert.equal(restores.length, 2);
    await fs.access(assets);
});

test('native integer proofs use the evaluated PlatformTarget of each inner build', async t => {
    const { dir, check } = await fixture(t);
    const project = path.join(dir, 'Demo.csproj');
    await fs.writeFile(project, `<Project Sdk="Microsoft.NET.Sdk">
        <PropertyGroup>
            <TargetFrameworks>net10.0;netstandard2.1</TargetFrameworks>
            <LangVersion>latest</LangVersion>
            <AllowUnsafeBlocks>true</AllowUnsafeBlocks>
            <PlatformTarget Condition="'$(TargetFramework)' == 'net10.0'">x86</PlatformTarget>
            <PlatformTarget Condition="'$(TargetFramework)' == 'netstandard2.1'">x64</PlatformTarget>
        </PropertyGroup>
    </Project>`);
    await fs.writeFile(path.join(dir, 'Demo.cs'), `using System;
        sealed class ProveAttribute : Attribute {}
        static class Widths { [Prove] static unsafe bool Wide() => sizeof(nint) == 8; }`);
    const { issues, counts, methods } = await check(project);
    assert.deepEqual(counts, { failed: 1, proved: 1 });
    assert.equal(issues.length, 1);
    assert.match(issues[0].message, /Wide \(nint 32\): returns false/);
    assert.deepEqual(Object.fromEntries(methods.map(m => [m.target, [m.proof.width, m.proof.ok]])),
        { 'net10.0': [32, false], 'netstandard2.1': [64, true] });
});

test('normal restore can be disabled without disabling proofs', async t => {
    const { dir, check, restores } = await fixture(t);
    const project = path.join(dir, 'Demo.csproj');
    await fs.writeFile(project, `<Project Sdk="Microsoft.NET.Sdk">
        <PropertyGroup><TargetFramework>net10.0</TargetFramework></PropertyGroup>
    </Project>`);
    await fs.writeFile(path.join(dir, 'Demo.cs'), `using System.Diagnostics.Contracts;
        public class Demo { public int Next(int n) { Contract.Ensures(Contract.Result<int>() > n); return n+1; } }`);
    const { issues, counts } = await check(project, { restoreMissingAssets: false });
    assert.deepEqual(counts, { failed: 1 });
    assert.equal(issues[0].code, 'PROVE001');
    assert.equal(restores.length, 0);
    assert.ok(!(await fs.readdir(dir)).includes('obj'));
    await check(project);
    assert.equal(restores.length, 1);
    await fs.access(path.join(dir, 'obj', 'project.assets.json'));
    assert.ok(!(await fs.readdir(dir)).includes('bin'));
});

test('refuses an output directory outside private storage', async t => {
    const { dir, check } = await fixture(t);
    const project = path.join(dir, 'Custom.csproj');
    await fs.writeFile(project, `<Project Sdk="Microsoft.NET.Sdk">
        <PropertyGroup>
            <TargetFramework>net10.0</TargetFramework>
            <OutputPath>normal/</OutputPath>
        </PropertyGroup>
    </Project>`);
    await assert.rejects(check(project), /Build failed/);
    assert.ok(!(await fs.readdir(dir)).includes('normal'));
});

const sdk = '<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net10.0</TargetFramework></PropertyGroup></Project>';

test('an old-style contract alone triggers discovery and a proof build with CONTRACTS_FULL', async t => {
    const { WorkspaceIndex } = require('../workspace');
    const { dir, check } = await fixture(t);
    const project = path.join(dir, 'Demo.csproj'), file = path.join(dir, 'Demo.cs');
    await fs.writeFile(project, sdk);
    await fs.writeFile(file, `using System.Diagnostics.Contracts;
        static class Demo {
            static int Ratio(int n) {
                if (n < 0) throw new System.ArgumentOutOfRangeException();
                Contract.EndContractBlock();
                return 10 / n;
            }
        }`);
    const { queue } = await new WorkspaceIndex().update([project, file], true);
    assert.deepEqual(queue, [project]);
    const { issues } = await check(queue[0]);
    assert.equal(issues.length, 1);
    assert.match(issues[0].message, /Ratio .*divides by zero.*n = 0/);
});

test('persistent proof cache separates changed obligations, settings, failures and corrupt data', async t => {
    const { dir, cache, check } = await fixture(t);
    const project = path.join(dir, 'Cache.csproj');
    const file = path.join(dir, 'Math.cs');
    const source = offset => `using System.Diagnostics.Contracts;
public static class MathTest {
    public static int A(int n) {
        Contract.Requires(n > 0 && n < 100);
        Contract.Ensures(Contract.Result<int>() > n);
        return n + ${offset};
    }
    public static int B(int n) {
        Contract.Requires(n > 0 && n < 1000);
        Contract.Ensures(Contract.Result<int>() > n);
        return n + 3;
    }
}`;
    await fs.writeFile(project, sdk);
    await fs.writeFile(file, source(1));
    const first = await check(project);
    assert.deepEqual(first.counts, { proved: 2 });
    // Two methods, each with a proof and a separate reachability batch.
    assert.equal(first.timing.requests, 4);
    assert.equal(first.timing.reused, 0);
    const artifact = (await fs.readdir(cache, { recursive: true })).find(s =>
        s.split(path.sep)[1] === 'bin' && s.endsWith('Cache.dll'));
    const before = (await fs.stat(path.join(cache, artifact))).mtimeMs;
    const warm = await check(project);
    assert.equal(first.timing.mode, 'cold');
    assert.equal(warm.timing.mode, 'warm');
    assert.equal(warm.timing.reused, 4);
    assert.equal((await fs.stat(path.join(cache, artifact))).mtimeMs, before, 'Reuse the up-to-date private DLL');
    await fs.writeFile(file, source(2));
    assert.equal((await check(project)).timing.reused, 2);
    await fs.writeFile(file, source(0));
    for (let i = 0; i < 2; i++) {
        const broken = await check(project);
        assert.equal(broken.timing.reused, 2);
        assert.deepEqual(broken.counts, { failed: 1, proved: 1 });
        assert.match(broken.issues[0].message, /A .*breaks its Ensures/);
    }
    await fs.writeFile(file, source(1));
    await check(project);
    assert.equal((await check(project, { timeout: 8 })).timing.reused, 0);
    assert.equal((await check(project, { timeout: 8 })).timing.reused, 4);
    await fs.writeFile(project, sdk.replace('</PropertyGroup>', '<DefineConstants>OTHER</DefineConstants></PropertyGroup>'));
    assert.equal((await check(project, { timeout: 8 })).timing.reused, 0);
    const folder = path.join(cache, 'solver-cache');
    const entries = await fs.readdir(folder);
    assert.equal(entries.length, 1);
    const entry = path.join(folder, entries[0]);
    assert.doesNotMatch(await fs.readFile(entry, 'utf8'), /MathTest|assert|declare-const/);
    await fs.writeFile(entry, 'corrupt');
    assert.equal((await check(project, { timeout: 8 })).timing.reused, 0);
    await clearProofCache(cache);
    await fs.access(path.join(cache, artifact));
    await check(project, { proofCache: false });
    await assert.rejects(fs.access(folder), { code: 'ENOENT' });
    assert.equal((await check(project)).timing.reused, 0);
});

test('changed referenced IL and broken assumptions invalidate callers', async t => {
    const { dir, check } = await fixture(t);
    const app = path.join(dir, 'App'), lib = path.join(dir, 'Lib');
    await fs.mkdir(app);
    await fs.mkdir(lib);
    const project = path.join(app, 'App.csproj');
    const helper = path.join(lib, 'Lib.cs');
    await fs.writeFile(path.join(lib, 'Lib.csproj'), sdk);
    await fs.writeFile(project, sdk.replace('</Project>',
        '<ItemGroup><ProjectReference Include="../Lib/Lib.csproj" /></ItemGroup></Project>'));
    await fs.writeFile(path.join(app, 'App.cs'), `using System.Diagnostics.Contracts;
public static class Caller {
    public static int Next(int x) {
        Contract.Requires(x >= 0 && x < 100);
        Contract.Ensures(Contract.Result<int>() > x);
        return Helper.Step(x);
    }
}`);
    const write = async (amount, contract = '') => fs.writeFile(helper, `using System.Diagnostics.Contracts;
public static class Helper {
    public static int Step(int x) { ${contract} return x + ${amount}; }
}`);
    await write(1);
    const first = await check(project);
    assert.ok(first.inputs.has(helper));
    assert.equal(first.counts.proved, 1);
    assert.ok((await check(project)).timing.reused > 0);
    await write(0);
    const inline = await check(project);
    assert.match(inline.issues[0].message, /Next .*breaks its Ensures/);
    const contract = 'Contract.Requires(x >= 0 && x < 100); Contract.Ensures(Contract.Result<int>() > x);';
    await write(1, contract);
    assert.equal((await check(project)).issues.length, 0);
    const cached = await check(project);
    assert.ok(cached.timing.reused >= 2);
    await write(0, contract);
    const broken = await check(project);
    assert.ok(broken.issues.some(i => /Step .*breaks its Ensures/.test(i.message)));
    assert.ok(broken.issues.some(i => /Next .*relies on/.test(i.message)));
    await write(1, contract.replace('x < 100', 'x < 50'));
    assert.ok((await check(project)).issues.some(i => /Next .*breaks the Requires/.test(i.message)));
});

const simple = `using System.Diagnostics.Contracts;
public static class Counter {
    public static int Next(int n) {
        Contract.Requires(n >= 0);
#if SAFE
        Contract.Requires(n < 100);
#endif
        Contract.Ensures(Contract.Result<int>() > n);
        return n + 1;
    }
}`;

test('warm builds reload imports, inputs and SDK selection and recover from compile errors', async t => {
    const { dir, check, worker } = await fixture(t);
    const project = path.join(dir, 'Counter.csproj');
    const source = path.join(dir, 'Counter.cs');
    const extra = path.join(dir, 'Extra.cs');
    const props = path.join(dir, 'Directory.Build.props');
    await fs.writeFile(project, sdk);
    await fs.writeFile(source, simple);
    const first = await check(project);
    assert.match(first.issues[0].message, /2147483647/);
    const original = worker.session.child;
    await fs.writeFile(props, '<Project><PropertyGroup><DefineConstants>SAFE</DefineConstants></PropertyGroup></Project>');
    await fs.writeFile(extra, 'invalid syntax');
    await assert.rejects(check(project, { log: () => {} }), /Build failed/);
    await fs.writeFile(extra, 'public class NewType {}');
    const second = await check(project);
    assert.equal(second.timing.mode, 'warm');
    assert.equal(worker.session.child, original);
    assert.ok(second.inputs.has(extra));
    assert.equal(second.issues.length, 0);
    assert.equal(second.counts.proved, 1);
    const standard = await check(project, { worker: undefined });
    assert.equal(standard.timing.mode, 'standard');
    assert.deepEqual(second.issues, standard.issues);
    await fs.unlink(extra);
    await fs.unlink(props);
    await fs.writeFile(path.join(dir, 'global.json'), '{}');
    const third = await check(project);
    assert.equal(third.timing.mode, 'cold');
    assert.notEqual(worker.session.child, original);
    assert.ok(!third.inputs.has(extra));
    assert.deepEqual(third.issues, first.issues);
    await fs.writeFile(path.join(dir, 'Directory.Build.rsp'), '-p:AssemblyName=FromResponseFile\n');
    const response = await check(project);
    assert.equal(response.timing.mode, 'standard');
    assert.equal(worker.session, undefined);
});

test('cancel stops a live build without retry, and idle shutdown releases its replacement', async t => {
    const { dir, check, worker } = await fixture(t);
    const project = path.join(dir, 'Counter.csproj');
    await fs.writeFile(project, sdk.replace('</Project>',
        '<Target Name="Notify" BeforeTargets="CoreCompile"><Warning Text="worker-started" /></Target></Project>'));
    await fs.writeFile(path.join(dir, 'Counter.cs'), simple);
    const controller = new AbortController();
    const messages = [];
    await assert.rejects(check(project, { signal: controller.signal, log: line => {
        messages.push(line);
        if (line.includes('worker-started')) controller.abort();
    } }), { name: 'AbortError' });
    assert.equal(worker.session, undefined);
    assert.ok(!messages.some(line => line.includes('using dotnet build')));
    worker.idleMs = 1500;
    // The idle timer starts when MSBuild finishes. On a busy host the
    // worker can close while the prover is still running, before check returns.
    const start = worker.start.bind(worker);
    let child;
    worker.start = (...args) => {
        const session = start(...args);
        child = session.child;
        return session;
    };
    const result = await check(project);
    assert.equal(result.timing.mode, 'cold');
    if (child.exitCode === null && child.signalCode === null)
        await require('node:events').once(child, 'close', { signal: AbortSignal.timeout(10000) });
    assert.equal(child.exitCode, 0);
    assert.equal(worker.session, undefined);
});

test('unexpected worker exit falls back to a fresh build, preserving diagnostics', async t => {
    const { dir, check, worker } = await fixture(t);
    const project = path.join(dir, 'Counter.csproj');
    await fs.writeFile(project, sdk);
    await fs.writeFile(path.join(dir, 'Counter.cs'), simple);
    const first = await check(project);
    const start = worker.start.bind(worker);
    worker.dispose();
    worker.start = (...args) => {
        const session = start(...args);
        session.child.kill();
        return session;
    };
    const next = await check(project, { log: () => {} });
    assert.equal(next.timing.mode, 'standard');
    assert.deepEqual(next.issues, first.issues);
    assert.equal(worker.session, undefined);
});

test('FsToolkit result tasks and workflows use managed proofs on save and during edits', async t => {
    const { check } = await fixture(t);
    const dir = path.resolve(extension, '../tests/fstoolkit-fsharp');
    const project = path.join(dir, 'Specs.fsproj'), file = path.join(dir, 'Specs.fs');
    const source = await fs.readFile(file, 'utf8');
    const saved = await check(project, { restoreMissingAssets: false });
    assert.deepEqual(saved.issues, []);
    for (const name of ['taskBuilder', 'asyncBuilder', 'taskMap', 'asyncMap', 'taskBind', 'asyncBind', 'awaitCompletedResult'])
        assert.equal(saved.methods.find(m => m.name === name)?.result, 'proved', name);

    const edit = source
        .replace(/let! x = validate n\s+return x \+ 1/g, binding => binding.replace('+ 1', '+ 2'))
        .replace(/\[<ProveFails\(".*"\)>\](?=\s+let (coldAsync|builderIdentity)\b)/g, '[<Prove>]');
    const live = await check(project, { snapshots: new Map([[file, edit]]) });
    assert.match(live.methods.find(m => m.name === 'coldAsync')?.result, /skipped: .*Async\.RunSynchronously/);
    assert.match(live.methods.find(m => m.name === 'builderIdentity')?.result, /skipped: comparing F# async builders/);
    for (const name of ['taskBuilder', 'asyncBuilder']) {
        const method = live.methods.find(m => m.name === name);
        assert.equal(method?.file, file);
        assert.match(method.result, /returns false/);
    }
});

test('unsaved F# files preserve compile order, source locations and the saved build', async t => {
    const { dir, cache, check } = await fixture(t);
    const project = path.join(dir, 'Preview.fsproj');
    const first = path.join(dir, 'Step.fs'), last = path.join(dir, 'Counter.fs');
    await fs.writeFile(project, sdk.replace('</Project>',
        '<ItemGroup><Compile Include="Step.fs"/><Compile Include="Counter.fs"/></ItemGroup></Project>'));
    const helper = 'module Step\nlet step (n:int) = n + 1\n';
    const code = `module Counter
open System.Diagnostics.Contracts
let next (n:int) =
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() > n)
    printf "onur"
    Step.step n
`;
    await fs.writeFile(first, helper);
    await fs.writeFile(last, code);
    const saved = await check(project);
    assert.match(saved.issues[0].message, /n = 2147483647 /);
    const snapshots = new Map([[last, '\n' + code], [first, helper.replace('n + 1', 'n')]]);
    const live = await check(project, { snapshots });
    assert.ok(live.inputs.has(first) && live.inputs.has(last));
    assert.equal(live.methods[0].file, last);
    assert.equal(live.methods[0].line, 4);
    assert.equal(live.issues.length, 1);
    assert.equal(live.issues[0].file, last);
    assert.equal(live.issues[0].line, 5);
    assert.match(live.issues[0].message, /n = 0 /);
    snapshots.set(last, code.replace('n >= 0', 'n > 0'));
    const requires = await check(project, { snapshots, worker: undefined });
    assert.match(requires.issues[0].message, /n = 1 /);
    snapshots.set(first, 'module Step\nlet step = ');
    await assert.rejects(check(project, { snapshots, log: () => {} }), /Build failed/);
    assert.deepEqual((await check(project)).issues, saved.issues);
    assert.equal(await fs.readFile(last, 'utf8'), code);
    assert.equal(await fs.readFile(first, 'utf8'), helper);
    assert.ok(!(await fs.readdir(cache)).some(name => name.startsWith('preview-')));
});

test('unsaved C# edits respect preconditions, preserve overflow witnesses and clean up on cancellation', async t => {
    const { dir, cache, check } = await fixture(t);
    const project = path.join(dir, 'Demo.csproj'), file = path.join(dir, 'Demo.cs');
    await fs.writeFile(project, sdk);
    await fs.writeFile(file, simple);
    const snapshots = new Map([[file, simple.replace('n + 1', 'n')]]);
    const result = await check(project, { snapshots });
    assert.match(result.issues[0].message, /n = 0 /);
    assert.deepEqual(result.methods[0].explanations[0].steps.map(s => s.detail),
        ['assumed', 'result = 0', '0 > 0 → false', 'false']);
    assert.equal(result.issues[0].file, file);
    assert.equal(await fs.readFile(file, 'utf8'), simple);
    assert.deepEqual((await fs.readdir(dir)).sort(), ['Demo.cs', 'Demo.csproj', 'cache']);
    snapshots.set(file, simple.replace('n + 1', 'n').replace('n >= 0', 'n == 57'));
    assert.match((await check(project, { snapshots })).issues[0].message, /n = 57 /);
    snapshots.set(file, simple);
    const overflow = await check(project, { snapshots });
    const [group] = require('../codeLens').methodGroups(simple, false, overflow.methods);
    assert.match(group.details, /Expression +L9 +n \+ 1\n +Values +2147483647 \+ 1/);
    assert.match(group.details, /Values +\(-2147483648\) > 2147483647/);
    assert.match(overflow.issues[0].message, /n = 2147483647 /);
    assert.deepEqual(overflow.methods[0].explanations[0].steps.map(s => s.detail), [
        'assumed', '2147483647 + 1 = 2147483648', 'Int32 wraps to -2147483648', 'result = -2147483648',
        '-2147483648 > 2147483647 → false', 'false'
    ]);
    const controller = new AbortController();
    await assert.rejects(check(project, { snapshots, signal: controller.signal,
        log: line => {
            if (line.startsWith('Checking ')) controller.abort();
            else if (/error /i.test(line)) t.diagnostic(line);
        } }), { name: 'AbortError' });
    assert.ok(!(await fs.readdir(cache)).some(name => name.startsWith('preview-')));
});

test('counterexamples select the actual path after a join and distinguish checked and unsigned arithmetic', async t => {
    const { dir, check } = await fixture(t);
    const project = path.join(dir, 'Path.csproj');
    await fs.writeFile(project, sdk);
    await fs.writeFile(path.join(dir, 'Ops.cs'), `using System.Diagnostics.Contracts;
public static class Ops {
    public static int Choose(int n) {
        Contract.Requires(n >= 0 && n < 10);
        Contract.Ensures(Contract.Result<int>() > n);
        int x;
        if (n == 0)
            x = n + 10;
        else
            x = n - 2;
        return x * 2;
    }
    public static int Checked(int n) {
        Contract.Requires(n >= 0);
        return checked(n + 1);
    }
    public static uint Unsigned(uint n) {
        Contract.Ensures(Contract.Result<uint>() > n);
        return n + 1;
    }
    public static int Good(int n) {
        Contract.Ensures(Contract.Result<int>() == n);
        return n;
    }
}`);
    const { methods } = await check(project);
    const pathOf = name => methods.find(m => m.name === name).explanations?.[0];
    const chosen = pathOf('Choose');
    assert.match(chosen.input, /^n = 1 /);
    assert.deepEqual(chosen.steps.map(s => s.detail), [
        'assumed', '→ line 10', '1 - 2 = -1', 'x = -1', '-1 * 2 = -2', 'result = -2', '-2 > 1 → false', 'false'
    ]);
    assert.ok(!chosen.steps.some(s => s.line === 8));
    assert.ok(pathOf('Checked').steps.some(s => s.detail === '2147483648 is outside the Int32 range'));
    assert.ok(!pathOf('Checked').steps.some(s => s.kind === 'Return'));
    assert.ok(pathOf('Unsigned').steps.some(s => s.detail === 'UInt32 wraps to 0'));
    assert.equal(pathOf('Good'), undefined);
});

test('F# purity convention adds checks and keeps explicit Pure checks across edits', async t => {
    const { dir, check } = await fixture(t);
    const project = path.join(dir, 'App.fsproj'), file = path.join(dir, 'App.fs');
    await fs.writeFile(project, `<Project Sdk="Microsoft.NET.Sdk">
        <PropertyGroup><TargetFramework>net10.0</TargetFramework></PropertyGroup>
        <ItemGroup><Compile Include="App.fs" /></ItemGroup>
    </Project>`);
    const code = `module App
open System.Diagnostics.Contracts
[<Pure>]
let marked () = 1
let read (x: int) =
    printfn "%d" x
    x
let ignored () = 2`;
    await fs.writeFile(file, code);
    assert.deepEqual((await check(project)).counts, { proved: 1 });
    const on = await check(project, { fsharpPurity: true });
    assert.deepEqual(on.counts, { proved: 1, failed: 1 });
    assert.match(on.issues[0].message, /violates F# purity convention/);
    assert.equal(on.issues[0].line, 5);
    const snapshots = new Map([[file, code.replace('printfn "%d" x', '()')]]);
    assert.deepEqual((await check(project, { fsharpPurity: true, snapshots })).counts, { proved: 2 });
});

test('F# purity leaves opaque helpers out and reports deterministic callers and clock reads', async t => {
    const { dir, check } = await fixture(t);
    const project = path.join(dir, 'App.fsproj');
    await fs.copyFile(path.resolve(extension, '../annotations/Prove.fs'), path.join(dir, 'Prove.fs'));
    await fs.writeFile(project, `<Project Sdk="Microsoft.NET.Sdk">
        <PropertyGroup><TargetFramework>net10.0</TargetFramework></PropertyGroup>
        <ItemGroup><Compile Include="Prove.fs" /><Compile Include="App.fs" /></ItemGroup>
    </Project>`);
    await fs.writeFile(path.join(dir, 'App.fs'), `module App
open System
open System.Runtime.CompilerServices
[<OpaqueDeterministic; MethodImpl(MethodImplOptions.NoInlining)>]
let normalize (text: string) = text.ToUpperInvariant()
[<Deterministic>]
let matches text stored = normalize text = stored
[<Deterministic>]
let ticks () = DateTime.UtcNow.Ticks
[<Deterministic>]
let uptime () = Environment.TickCount64 >= 0L
[<Deterministic>]
let discard () =
    Random.Shared.Next(10) |> ignore
    0
let identity (n: int) = n`);
    const { counts, methods, issues, coverage } = await check(project, { fsharpPurity: true, lineCoverage: true });
    assert.deepEqual(counts, { conditional: 1, failed: 2, proved: 2 });
    const hits = coverage.flatMap(point => point.hits);
    assert.ok(hits.some(h => h.method.includes('::matches(') && h.kind === 'conditional'));
    assert.ok(!hits.some(h => /::(ticks|discard)\(/.test(h.method)));
    assert.equal(methods.some(m => m.name === 'normalize'), false);
    assert.match(methods.find(m => m.name === 'matches').result, /conditional on .*App::normalize/);
    assert.equal(issues.length, 2);
    assert.ok(issues.every(issue => !issue.warning));
    assert.ok(issues.some(issue => /different results .*first call DateTime\.UtcNow .*second call DateTime\.UtcNow/.test(issue.message)));
    assert.ok(issues.some(issue => /violates \[Deterministic\] purity: advances Random\.Shared state/.test(issue.message)));
});

test('Pure reports the write inside the C# helper and keeps its caller', async t => {
    const { dir, check } = await fixture(t);
    const project = path.join(dir, 'App.csproj'), file = path.join(dir, 'App.cs');
    await fs.writeFile(project, sdk);
    await fs.writeFile(file, `using System.Diagnostics.Contracts;
sealed class Counter {
    int count;
    [Pure] public int Read() => Bump();
    int Bump() => ++count;
}`);
    const result = await check(project);
    assert.deepEqual(result.counts, { failed: 1 });
    assert.match(result.issues[0].message, /violates \[Pure\]/);
    assert.equal(result.issues[0].line, 4);
    assert.deepEqual(result.issues[0].trace.map(at => at.method), ['Counter::Read', 'Counter::Bump']);
});

test('allocation traces keep the actual caller lines across unsaved files', async t => {
    const { dir, check } = await fixture(t);
    const project = path.join(dir, 'App.csproj'), root = path.join(dir, 'App.cs'), helper = path.join(dir, 'Buffers.cs');
    await fs.writeFile(project, sdk);
    const app = `sealed class NoAllocAttribute : System.Attribute {}
static class App {
    [NoAlloc] public static int Read(int n) => Buffers.Length(n);
}`;
    const buffers = `static class Buffers {
    public static int Length(int n) => Make(n).Length;
    static int[] Make(int n) => new int[2];
}`;
    await fs.writeFile(root, app);
    await fs.writeFile(helper, buffers);
    const result = await check(project, { snapshots: new Map([[helper, '\n' + buffers], [root, '\n' + app]]) });
    assert.deepEqual(result.counts, { failed: 1 });
    assert.equal(result.methods[0].file, root);
    assert.equal(result.methods[0].name, 'Read');
    assert.equal(result.methods[0].line, 3);
    assert.equal(result.issues[0].file, helper);
    assert.deepEqual(result.issues[0].trace.map(f => [f.method, f.file, f.line]), [
        ['App::Read', root, 3], ['Buffers::Length', helper, 2], ['Buffers::Make', helper, 3]
    ]);
});

test('Quick Fix proves all targets and refuses to break an existing caller', async t => {
    const { overflowEdit, verified } = require('../quickFix');
    const { dir, check } = await fixture(t);
    const project = path.join(dir, 'App.csproj'), file = path.join(dir, 'Next.cs');
    await fs.writeFile(project, sdk.replaceAll('TargetFramework', 'TargetFrameworks').replace('net10.0', 'net10.0;netstandard2.1'));
    const text = simple.replace(/#if SAFE[\s\S]*?#endif\n/, '');
    await fs.writeFile(file, text);
    async function preview(source) {
        const inspect = code => check(project, { snapshots: new Map([[file, code]]) });
        const before = await inspect(source);
        const issue = before.issues.find(i => i.message.includes('breaks its Ensures'));
        const edit = overflowEdit(source, issue);
        assert.equal(edit.condition, 'n < int.MaxValue');
        const after = await inspect(edit.text);
        return { after, valid: verified(before, after, issue) };
    }
    const fixed = await preview(text);
    assert.deepEqual(fixed.after.counts, { proved: 2 });
    assert.equal(fixed.valid, true);
    const caller = await preview(text + `
static class Client {
    public static int Existing() {
        Contract.Ensures(true);
        return Counter.Next(int.MaxValue);
    }
}`);
    assert.ok(caller.after.issues.some(i => i.message.includes('breaks the Requires')));
    assert.equal(caller.valid, false);
    assert.equal(await fs.readFile(file, 'utf8'), text);
});

test('hover binds overloads in unchecked callers and maps each failed requirement to the live source', async t => {
    const { dir: root, check } = await fixture(t);
    // VS Code keeps its build cache outside the project's Compile glob.
    const dir = path.join(root, 'src');
    await fs.mkdir(dir);
    const project = path.join(dir, 'Caller.csproj');
    const counter = path.join(dir, 'Counter.cs'), app = path.join(dir, 'App.cs');
    await fs.writeFile(project, sdk);
    const methods = `using System.Diagnostics.Contracts;
public static class Counter {
    public static int Next(int n) {
        Contract.Requires(n >= 0);
        Contract.Requires(n < int.MaxValue);
        Contract.Ensures(Contract.Result<int>() > n);
        return n + 1;
    }
    public static long Next(long n) {
        Contract.Requires(n > 10);
        return n;
    }
}`;
    await fs.writeFile(counter, methods);
    const caller = `using System.Diagnostics.Contracts;
public static class App {
    public static int Run(int x) {
        Contract.Requires(x > -5);
        return Counter.Next(x);
    }
    public static long Direct() => Counter.Next(7L);
}`;
    await fs.writeFile(app, caller);
    const disk = await check(project);
    assert.equal(disk.issues.length, 2);
    const sites = disk.calls.get(app);
    assert.match(sites.get(4)[0].callee.signature, /n: Int32/);
    const unchecked = sites.get(6)[0];
    assert.match(unchecked.callee.signature, /n: Int64/);
    assert.equal(unchecked.callee.clauses[0].expression, 'n > 10');
    assert.deepEqual(unchecked.warnings, []);
    assert.deepEqual(disk.issues.map(d => d.violation.clause.line), [3, 4]);
    assert.ok(disk.issues.every(d => d.violation.clause.file === counter && d.violation.range.column === 28));
    const preview = await check(project, { snapshots: new Map([
        [app, '\n' + caller.replace('Next(x)', 'Next(-1)')], [counter, '\n' + methods.replace('n >= 0', 'n >= 1')]
    ]) });
    assert.equal(preview.issues.length, 1);
    assert.equal(preview.calls.get(app).get(5)[0].callee.clauses[0].expression, 'n >= 1');
    assert.deepEqual(preview.issues[0].violation.range, { line: 5, column: 28, length: 2 });
    assert.equal(preview.issues[0].violation.clause.file, counter);
    assert.equal(preview.issues[0].violation.clause.line, 4);
    assert.equal(await fs.readFile(counter, 'utf8'), methods);
});

test('ordinary guards enable caller checks without contract annotations', async t => {
    const { dir, check } = await fixture(t);
    const project = path.join(dir, 'App.csproj'), file = path.join(dir, 'App.cs');
    await fs.writeFile(project, sdk);
    await fs.writeFile(file, `using System;
static class Example {
    static void Use(string path) {
        ArgumentException.ThrowIfNullOrEmpty(path);
    }
    static void Read(string path) {
        ArgumentNullException.ThrowIfNull(path);
        Use(path);
    }
}`);
    const result = await check(project);
    assert.deepEqual(result.counts, { proved: 1, failed: 1 });
    assert.match(result.issues[0].message, /ThrowIfNullOrEmpty/);
    assert.equal(result.issues[0].line, 7);
});

test('NoOverflow shows the exact product and wrap, then proves a widened product', async t => {
    const { dir, check } = await fixture(t);
    const app = path.join(dir, 'src');
    await fs.mkdir(app);
    const project = path.join(app, 'App.csproj'), file = path.join(app, 'App.cs');
    await fs.writeFile(project, sdk);
    const source = `using System.Diagnostics.Contracts;
sealed class NoOverflowAttribute : System.Attribute {}
static class Pricing {
    [NoOverflow] public static int Total(int price, int quantity) {
        Contract.Requires(price == 46341 && quantity == 46341);
        return price * quantity;
    }
}`;
    await fs.writeFile(file, source);
    const result = await check(project, { lineCoverage: true });
    assert.deepEqual(result.counts, { failed: 1 });
    assert.equal(result.issues[0].line, 5);
    const { coverageByFile } = require('../coverage');
    assert.equal(coverageByFile([[project, result]]).get(file).lines.get(5).failed, true);
    assert.ok(result.coverage.every(point => !point.hits.length));
    assert.match(result.issues[0].message, /overflows \(unchecked mul, Int32\)/);
    const steps = result.methods[0].explanations[0].steps;
    assert.ok(steps.some(s => s.detail === '46341 * 46341 = 2147488281'));
    assert.ok(steps.some(s => s.detail === 'Int32 wraps to -2147479015'));
    const widened = source.replace('int Total', 'long Total').replace('return price', 'return (long)price');
    const snapshots = new Map([[file, widened]]);
    assert.deepEqual((await check(project, { snapshots })).counts, { proved: 1 });
});

test('vacuous proofs fail and unsaved edits can leave only nonblocking warnings', async t => {
    const { dir, check } = await fixture(t);
    const app = path.join(dir, 'src');
    await fs.mkdir(app);
    const project = path.join(app, 'App.csproj'), file = path.join(app, 'Bounds.cs');
    await fs.writeFile(project, sdk);
    const source = `using System.Diagnostics.Contracts;
static class Bounds {
    public static int Next(int n) {
        Contract.Requires(n > 100);
        Contract.Requires(n < 50);
        if (n <= 100) Contract.Assert(false);
        return n;
    }
}`;
    await fs.writeFile(file, source);
    const disk = await check(project);
    assert.deepEqual(disk.counts, { failed: 1 });
    assert.deepEqual(disk.issues.map(d => [d.code, d.warning, d.line]), [['PROVE004', false, 4]]);
    const snapshots = new Map([[file, source.replace('n < 50', 'n > 0')]]);
    const preview = await check(project, { snapshots });
    assert.deepEqual(preview.counts, { proved: 1 });
    assert.deepEqual(preview.issues.map(d => [d.code, d.warning, d.line]),
        [['PROVE005', true, 4], ['PROVE006', true, 5]]);
});

test('EquivalentTo shows both results and rechecks an unsaved correction', async t => {
    const { dir, check } = await fixture(t);
    const app = path.join(dir, 'src');
    await fs.mkdir(app);
    const project = path.join(app, 'App.csproj'), file = path.join(app, 'Halves.cs');
    await fs.writeFile(project, sdk);
    const source = `sealed class EquivalentToAttribute(string name) : System.Attribute {
    public string Reference { get; } = name;
}
static class Halves {
    static int Reference(int x) => x / 2;
    [EquivalentTo(nameof(Reference))]
    static int Shift(int x) => x >> 1;
}`;
    await fs.writeFile(file, source);
    const disk = await check(project);
    assert.deepEqual(disk.counts, { failed: 1 });
    assert.equal(disk.issues[0].file, file);
    assert.equal(disk.issues[0].line, 6);
    assert.match(disk.issues[0].message, /differs from Halves::Reference .*returned -\d+, reference returned -?\d+.*when x = -\d+/);
    const snapshots = new Map([[file, source.replace('x >> 1', '(x < 0 ? x + 1 : x) >> 1')]]);
    const fixed = await check(project, { snapshots });
    assert.deepEqual(fixed.issues, []);
    assert.deepEqual(fixed.counts, { proved: 1 });
    assert.match(fixed.methods[0].result, /equivalent to Reference/);
});

test('Deterministic shows both calls and proves that a field cancels out', async t => {
    const { dir, check } = await fixture(t);
    const app = path.join(dir, 'src');
    await fs.mkdir(app);
    const project = path.join(app, 'App.csproj'), file = path.join(app, 'Pricing.cs');
    await fs.writeFile(project, sdk);
    const source = `sealed class DeterministicAttribute : System.Attribute {}
public static class Pricing {
    public static int Offset;
    [Deterministic]
    public static int Price(int n) => n + Offset;
}`;
    await fs.writeFile(file, source);
    const disk = await check(project);
    assert.deepEqual(disk.counts, { failed: 1 });
    assert.equal(disk.issues[0].file, file);
    assert.equal(disk.issues[0].line, 4);
    assert.match(disk.issues[0].message, /first call returned .+, second call returned .+.*first call Pricing::Offset .*second call Pricing::Offset/);
    const snapshots = new Map([[file, source.replace('n + Offset', 'n + Offset - Offset')]]);
    const fixed = await check(project, { snapshots });
    assert.deepEqual(fixed.issues, []);
    assert.deepEqual(fixed.counts, { proved: 1 });
    assert.match(fixed.methods[0].result, /proved \(deterministic\)/);
});

test('AnyCPU editor proofs ignore the CLI width environment', async t => {
    const { dir, check } = await fixture(t);
    const project = path.join(dir, 'Demo.csproj');
    await fs.writeFile(project, sdk);
    await fs.writeFile(path.join(dir, 'Demo.cs'), 'static class Demo { public static int Divide(int n) => 100 / n; }');
    const saved = process.env.PROVE_WIDTHS;
    try {
        delete process.env.PROVE_WIDTHS;
        const baseline = await check(project, { inferContracts: true, proofCache: false });
        const width = baseline.proofs[0].width;
        process.env.PROVE_WIDTHS = width === 64 ? '32' : '64';
        const result = await check(project, { inferContracts: true, proofCache: false });
        assert.deepEqual(result.proofs.map(p => p.width), [width]);
    } finally {
        if (saved === undefined) delete process.env.PROVE_WIDTHS;
        else process.env.PROVE_WIDTHS = saved;
    }
});

test('contract inference previews verified C# and F# guards and postconditions without saving', async t => {
    const { inferenceEdit, verified } = require('../quickFix');
    const { methodGroups } = require('../codeLens');
    const { dir, check } = await fixture(t);
    for (const ext of ['cs', 'fs']) {
        const fsharp = ext === 'fs';
        const app = path.join(dir, ext);
        await fs.mkdir(app);
        const project = path.join(app, 'Example.' + ext + 'proj'), file = path.join(app, 'Demo.' + ext);
        await fs.writeFile(project, fsharp ? sdk.replace('</Project>', '<ItemGroup><Compile Include="Demo.fs" /></ItemGroup></Project>') : sdk);
        const source = fsharp ? 'module Demo\nlet divide (n: int) = 100 / n\nlet other (k: int) = 7 / k\n'
            : 'public static class Demo {\n    public static int Divide(int n) => 100 / n;\n    public static int Other(int k) => 7 / k;\n}\n';
        await fs.writeFile(file, source);
        const disk = await check(project, { inferContracts: true });
        assert.deepEqual(disk.counts, { failed: 2 });
        const method = disk.methods[0];
        assert.equal(method.suggestions.length, 2);
        assert.match(methodGroups(source, fsharp, disk.methods)[0].details, /Contract\.Ensures/);
        const edit = inferenceEdit(source, method);
        assert.match(edit.text, /Contract\.Requires\(n (!=|<>) 0\)/);
        const snapshots = new Map([[file, edit.text]]);
        const result = await check(project, { inferContracts: true, snapshots });
        assert.deepEqual(result.counts, { proved: 1, failed: 1 });
        assert.equal(result.issues.length, 1);
        assert.ok(result.issues[0].line > disk.issues[1].line);
        assert.equal(verified(disk, result, method, edit), true);
        for (const change of [{ line: disk.issues[1].line }, { column: result.issues[0].column + 1 },
            { message: 'different failure' }, { file: 'another.cs' }]) {
            const issues = [{ ...result.issues[0], ...change }];
            assert.equal(verified(disk, { ...result, issues }, method, edit), false);
        }
        assert.equal(await fs.readFile(file, 'utf8'), source);
    }
});

test('discover contracts on plain C# and F# and privately verify an edit before applying', async t => {
    const { proposals, proposalEdit, verifiedProposal } = require('../discovery');
    const { dir, check } = await fixture(t);
    for (const ext of ['cs', 'fs']) {
        const fsCode = ext === 'fs', app = path.join(dir, ext);
        await fs.mkdir(app);
        const project = path.join(app, 'Demo.' + ext + 'proj'), file = path.join(app, 'Demo.' + ext);
        await fs.writeFile(project, fsCode ? sdk.replace('</Project>', '<ItemGroup><Compile Include="Demo.fs" /></ItemGroup></Project>') : sdk);
        const text = fsCode ? 'module Demo\nlet divide (n: int) = 100 / n\nlet identity (n: int) = n\n'
            : 'public sealed class Demo {\n    public int divide(int n) => 100 / n;\n    public static int identity(int n) => n;\n}\n';
        await fs.writeFile(file, text);
        const before = await check(project, { suggest: true, suggestBudget: 5000 });
        assert.deepEqual(before.issues, []);
        assert.deepEqual(before.counts, {});
        assert.equal(before.proofs.length, 0);
        const rows = proposals(before);
        for (const [name, pattern] of [['divide', /Requires/], ['identity', /Pure/]]) {
            const item = rows.find(row => row.name === name);
            assert.equal(item.file, file);
            const edit = proposalEdit(text, item, item.choices.find(c => pattern.test(c[0])));
            const after = await check(project, { snapshots: new Map([[file, edit.text]]) });
            assert.ok(verifiedProposal(before, after, item), JSON.stringify(after.issues));
            assert.equal(await fs.readFile(file, 'utf8'), text);
        }
    }
});

test('stream quicksort advice, then verify a void edit without accepting any guesses', async t => {
    const { proposals, proposalEdit, verifiedProposal, reviewEntries } = require('../discovery');
    const { dir, check } = await fixture(t);
    const app = path.join(dir, 'quicksort');
    await fs.mkdir(app);
    const project = path.join(app, 'Sort.csproj'), file = path.join(app, 'Sort.cs');
    const source = await fs.readFile(path.join(extension, '../tests/discovery/QuickSort.cs'), 'utf8');
    await fs.writeFile(project, sdk);
    await fs.writeFile(file, source);
    const streamed = [];
    const before = await check(project, { suggest: true, suggestBudget: 100, onDiscovery: r => streamed.push(r) });
    assert.deepEqual(streamed, before.discoveries);
    assert.deepEqual(before.issues, []);
    assert.deepEqual(before.proofs, []);
    const swap = proposals(before).find(i => i.name === 'Swap');
    assert.ok(reviewEntries(swap).every(e => e.readOnly));
    assert.match(reviewEntries(swap)[0].choice.join(' '), /i < values.Length.*j < values.Length/);
    const text = 'public class Demo {\n    public static void Put(int[] values, int i) => values[i] = 1;\n}';
    const snapshots = new Map([[file, text]]);
    const preview = await check(project, { snapshots, suggest: true, suggestBudget: 5000 });
    const [put] = proposals(preview);
    const edit = proposalEdit(text, put, put.choices.find(c => c[0].includes('Requires')));
    assert.ok(!edit.text.includes('return '));
    snapshots.set(file, edit.text);
    const after = await check(project, { snapshots });
    assert.ok(verifiedProposal(preview, after, put));
    assert.equal(await fs.readFile(file, 'utf8'), source);
});

test('discovery offers standalone null checks only on request and respects nullable metadata', async t => {
    const { proposals } = require('../discovery');
    const { dir, check } = await fixture(t);
    const project = path.join(dir, 'Nullable.csproj');
    await fs.writeFile(project, sdk);
    await fs.writeFile(path.join(dir, 'Sample.cs'), `#nullable enable
public static class Sample {
    public static int Optional(string? value) => value!.Length;
    public static int Required(string value) => value.Length;
}`);
    const checks = async suggestNullChecks => {
        const result = await check(project, { suggest: true, suggestBudget: 5000, suggestNullChecks });
        assert.deepEqual(result.issues, []);
        return proposals(result).filter(p => p.choices.some(c => c[0].includes('value != null'))).map(p => p.name);
    };
    assert.deepEqual(await checks(false), []);
    assert.deepEqual(await checks(true), ['Optional']);
});

test('range and result proposals reprove, helper bounds remain copy-only', async t => {
    const { proposals, reviewEntries, proposalEdit, verifiedProposal } = require('../discovery');
    const { dir, check } = await fixture(t);
    const app = path.join(dir, 'relations');
    await fs.mkdir(app);
    const project = path.join(app, 'Relations.csproj'), file = path.join(app, 'Demo.cs');
    await fs.writeFile(project, sdk);
    const source = `#nullable enable
public static class Demo {
    public static int Window(string text, int start, int count) => text.Substring(start, count).Length;
    public static int At(System.Collections.Generic.List<int> items, int index) => items[index];
    public static int Forward(System.Collections.Generic.List<int> values, int i) => At(values, i);
}`;
    await fs.writeFile(file, source);
    const before = await check(project, { suggest: true, suggestBudget: 5000 });
    const rows = proposals(before);
    const forward = rows.find(row => row.name === 'Forward');
    const hint = reviewEntries(forward).find(entry => entry.readOnly);
    assert.deepEqual(hint.choice, ['Contract.Requires(i >= 0 && i < values.Count);']);
    assert.equal(proposalEdit(source, forward, hint.choice), undefined);
    const window = rows.find(row => row.name === 'Window');
    const clauses = window.choices.find(c => c[0].startsWith('Contract.Requires'));
    assert.deepEqual(clauses, ['Contract.Requires(start >= 0 && count >= 0 && count <= text.Length - start);',
        'Contract.Ensures(Contract.Result<int>() == count);']);
    const edit = proposalEdit(source, window, clauses);
    const after = await check(project, { snapshots: new Map([[file, edit.text]]) });
    assert.ok(verifiedProposal(before, after, window), JSON.stringify(after.issues));
    const broken = edit.text.replace('return text.Substring(start, count).Length;', 'return 0;');
    const faulty = await check(project, { snapshots: new Map([[file, broken]]) });
    assert.equal(verifiedProposal(before, faulty, window), false);
    assert.ok(faulty.issues.some(issue => /Ensures/.test(issue.message)));
    assert.equal(await fs.readFile(file, 'utf8'), source);
});

test('scoped suggestions isolate overloads and modules and reprove a combined unsaved edit', async t => {
    const { scopes, combine } = require('../contractActions');
    const { proposals, scopedEntries, verifiedSelection } = require('../discovery');
    const { dir, check } = await fixture(t);
    for (const ext of ['cs', 'fs']) {
        const fsCode = ext === 'fs', app = path.join(dir, ext);
        await fs.mkdir(app);
        const project = path.join(app, 'Demo.' + ext + 'proj'), file = path.join(app, 'Demo.' + ext);
        await fs.writeFile(project, fsCode ? sdk.replace('</Project>', '<ItemGroup><Compile Include="Demo.fs" /></ItemGroup></Project>') : sdk);
        const text = fsCode ? `module Demo
module Bounds =
    let clamp (x: int) =
        if x < 0 then 0
        elif x > 100 then 100
        else x
    let identity (x: int) = x
module Other =
    let clamp (x: int) = x
` : `public sealed class Demo {
    public static long clamp(long x) => x;
    public int clamp(int x)
    {
        if (x < 0) return 0;
        if (x > 100) return 100;
        return x;
    }
    public static int identity(int x)
    {
        int Local(int y) => y;
        return Local(x);
    }
}
`;
        if (!fsCode) {
            // Identical basename and line number, different compiler input.
            await fs.mkdir(path.join(app, 'Other'));
            await fs.writeFile(path.join(app, 'Other', 'Demo.cs'),
                'class Other {\n\n    public int clamp(int x) => x;\n}');
        }
        const disk = text.replaceAll('100', '50');
        await fs.writeFile(file, disk);
        const targets = scopes(text, file, 4);
        for (const scope of targets.slice(0, 2)) {
            const snapshots = new Map([[file, text]]);
            const before = await check(project, { suggest: true, suggestBudget: 15000, discoveryScope: { ...scope, file }, snapshots });
            const rows = proposals(before);
            assert.deepEqual(rows.map(r => r.name).sort(), scope === targets[0] ? ['clamp'] :
                fsCode ? ['clamp', 'identity'] : ['clamp', 'clamp', 'identity']);
            const entries = scopedEntries(text, rows);
            const selected = entries.filter(e => e.picked);
            const preview = combine(text, selected);
            assert.match(preview.text, /Contract.Result<int>\(\) >= 0/);
            assert.match(preview.text, /Contract.Result<int>\(\) <= 100/);
            assert.match(preview.text, /Contracts.Pure/);
            assert.doesNotMatch(preview.text, /NoAlloc/);
            const after = await check(project, { snapshots: snapshots.set(file, preview.text) });
            assert.ok(verifiedSelection(before, after, rows, preview.changes),
                JSON.stringify({ preview: preview.text, issues: after.issues }));
            assert.equal(await fs.readFile(file, 'utf8'), disk);
        }
    }
});

test('F# Boolean counterexample retains parameter order, source and exact scalar values', async t => {
    const { dir, check } = await fixture(t);
    const { methodGroups } = require('../codeLens');
    const { testCall, sourceModule } = require('../unquote');
    const project = path.join(dir, 'Demo.fsproj');
    await fs.writeFile(project, `<Project Sdk="Microsoft.NET.Sdk">
        <PropertyGroup><TargetFramework>net10.0</TargetFramework></PropertyGroup>
        <ItemGroup><Compile Include="Prove.fs" /><Compile Include="Demo.fs" /></ItemGroup>
    </Project>`);
    await fs.copyFile(path.join(extension, '../annotations/Prove.fs'), path.join(dir, 'Prove.fs'));
    const code = `module Demo
[<Prove>]
let within (limit: int64) (amount: int64) (fee: int64) (active: bool) =
    Prove.Assume(limit = 9007199254740993L && amount = limit && fee = 1L && active)
    amount + fee = limit

[<Prove>]
let private hidden (n: int) = n <> 0

[<Prove>]
let nonempty (xs: int[]) = xs.Length > 0`;
    const file = path.join(dir, 'Demo.fs');
    await fs.writeFile(file, code);
    const { methods } = await check(project);
    const method = methods.find(m => m.name === 'within');
    const [e] = method.explanations;
    assert.equal(testCall(code.split('\n')[2], method, e, sourceModule(code.split('\n'), 2)),
        'global.Demo.within 9007199254740993L 9007199254740993L 1L true');
    const [group] = methodGroups(code, true, [method]);
    assert.match(group.details, /Expression +L5 +amount \+ fee = limit\n +Values +9007199254740993 \+ 1 = 9007199254740993/);
    assert.match(group.details, /9007199254740994 = 9007199254740993 → false/);
    for (const name of ['hidden', 'nonempty']) {
        const other = methods.find(m => m.name === name);
        assert.match(other.result, /returns false/);
        assert.ok(!other.explanations?.some(e => e.testableSpec));
    }
    const fixed = await check(project, { snapshots: new Map([[file, code.replace('amount + fee = limit', 'amount + fee = limit + fee')]]) });
    const good = fixed.methods.find(m => m.name === 'within');
    assert.equal(good.result, 'proved');
    assert.ok(!good.explanations);
});

test('proof coverage confirms only feasible lines in C# and F# helpers, including unsaved snapshots', async t => {
    const { dir, check } = await fixture(t);
    for (const [language, text] of [
        ['cs', `using System.Diagnostics.Contracts;
public static class Pricing {
    static int Price(int n) {
        if (n < 0)
            return 99;
        return n;
    }
    public static int Charge(int n) {
        Contract.Requires(n >= 0);
        Contract.Ensures(Contract.Result<int>() == n);
        return Price(n);
    }
    public static int Other(int n) => n + 1;
}`],
        ['fs', `module Pricing
open System.Diagnostics.Contracts
[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let Price (n: int) =
    if n < 0 then
        99
    else
        n
let Charge (n: int) =
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() = n)
    Price n
let Other (n: int) = n + 1`]
    ]) {
        const root = path.join(dir, language);
        await fs.mkdir(root);
        const project = path.join(root, 'Pricing.' + language + 'proj');
        const file = path.join(root, 'Pricing.' + language);
        await fs.writeFile(project, `<Project Sdk="Microsoft.NET.Sdk">
            <PropertyGroup><TargetFramework>net10.0</TargetFramework></PropertyGroup>
            ${language === 'fs' ? '<ItemGroup><Compile Include="Pricing.fs" /></ItemGroup>' : ''}
        </Project>`);
        await fs.writeFile(file, text);
        const baseline = await check(project);
        assert.deepEqual(baseline.coverage, []);
        const snapshot = '\n' + text;
        const result = await check(project, { lineCoverage: true, snapshots: new Map([[file, snapshot]]) });
        assert.deepEqual(result.counts, baseline.counts);
        assert.equal(result.counts.proved, 1);
        const lines = snapshot.split('\n');
        const at = fragment => {
            const points = result.coverage.filter(p => p.file === file && lines[p.line]?.trim() === fragment);
            assert.ok(points.length > 0, JSON.stringify(result.coverage));
            return points.flatMap(point => point.hits);
        };
        assert.deepEqual(at(language === 'cs' ? 'return 99;' : '99'), []);
        assert.deepEqual(at(language === 'cs' ? 'public static int Other(int n) => n + 1;' : 'let Other (n: int) = n + 1'), []);
        for (const fragment of language === 'cs' ? ['return n;', 'return Price(n);'] : ['n', 'Price n'])
            assert.ok(at(fragment).some(hit => hit.method.includes('::Charge(') && hit.kind === 'proved'), JSON.stringify(result.coverage));
    }
});

test('ownership coverage shows reads, writes, escapes and conditional receiver checks', async t => {
    const { dir, check } = await fixture(t);
    const project = path.join(dir, 'Demo.csproj'), file = path.join(dir, 'Consumer.cs');
    await fs.writeFile(project, sdk);
    await fs.copyFile(path.resolve(extension, '../annotations/Prove.cs'), path.join(dir, 'Prove.cs'));
    const source = `interface ISettings { string this[string key] { get; } }
sealed class Settings { public int Retries { get; set; } }
static class Consumer {
    static Settings cache;
    [CheckOwnership]
    static int Read([Borrowed] Settings settings) => settings.Retries;
    static int Change([Borrowed] Settings settings) {
        settings.Retries = 10;
        return Read(settings);
    }
    static int Copy([Borrowed] Settings settings) {
        var copy = new Settings { Retries = settings.Retries };
        return Read(copy);
    }
    static void Keep([Borrowed] Settings settings) => cache = settings;
    [AssumeBorrowedReceiver(typeof(ISettings), "get_Item", typeof(string))]
    static string Trusted([Borrowed] ISettings settings) => settings["key"];
    static string Unknown([Borrowed] ISettings settings) => settings["key"];
}`;
    await fs.writeFile(file, source);
    const result = await check(project, { lineCoverage: true });
    const { coverageByFile, visibleLines } = require('../coverage');
    const entry = coverageByFile([[project, result]]).get(file);
    const lines = source.split('\n');
    const rows = visibleLines(entry, { fileName: file, lineCount: lines.length, getText: () => source });
    const at = text => rows.find(r => lines[r.line].includes(text));
    assert.equal(at('int Read').kind, 'proved');
    assert.ok([...at('int Read').details].every(d => d.startsWith('Ownership analysis')));
    assert.equal(at('settings.Retries = 10').kind, 'failed');
    assert.equal(at('return Read(settings)').kind, 'unknown');
    assert.match([...at('return Read(settings)').notes].join(), /write through a shared borrow/);
    assert.equal(at('var copy').kind, 'proved');
    assert.equal(at('return Read(copy)').kind, 'proved');
    assert.equal(at('cache = settings').kind, 'failed');
    assert.equal(at('string Trusted').kind, 'partial');
    assert.match([...at('string Trusted').notes].join(), /trusted receiver contract/);
    assert.equal(at('string Unknown').kind, 'unknown');
    assert.match([...at('string Unknown').notes].join(), /skipped:/);

    await fs.writeFile(path.join(dir, 'dotnet-prove.json'), JSON.stringify({
        trust: [{ type: 'ISettings', members: 'getters', contracts: ['BorrowedReceiver'] }]
    }));
    const approved = await check(project, { lineCoverage: true });
    const updated = coverageByFile([[project, approved]]).get(file);
    const accepted = visibleLines(updated, { fileName: file, lineCount: lines.length, getText: () => source })
        .find(r => lines[r.line].includes('string Unknown'));
    assert.equal(accepted.kind, 'partial');
    assert.match([...accepted.notes].join(), /accepted by policy/);
});

test('a parameterless refutation overrides successful coverage of the same helper', async t => {
    const { dir, check } = await fixture(t);
    const project = path.join(dir, 'App.csproj'), file = path.join(dir, 'App.cs');
    await fs.writeFile(project, sdk);
    await fs.writeFile(file, `class ProveAttribute : System.Attribute {}
static class Checks {
    static int Divide(int n) => 10 / n;
    [Prove] static bool Good() => Divide(1) == 10;
    [Prove] static bool Bad() => Divide(0) == 0;
    [Prove] static bool Broken() => false;
}`);
    const result = await check(project, { lineCoverage: true });
    const { coverageByFile } = require('../coverage');
    const { lines } = coverageByFile([[project, result]]).get(file);
    assert.equal(lines.get(2).proved, 1);
    assert.equal(lines.get(2).failed, true);
    assert.equal(lines.get(5).failed, true);
});
