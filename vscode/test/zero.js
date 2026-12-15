// Integration tests for the optional Zero SDK. Run after packaging for this host.
'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs/promises');
const os = require('node:os');
const path = require('node:path');
const { checkProject } = require('../check');
const { BuildWorker } = require('../dotnet');
const { WorkspaceIndex } = require('../workspace');

async function fixture(t, lang, type, targets, text) {
    const dir = await fs.realpath(await fs.mkdtemp(path.join(os.tmpdir(), 'prove zero ')));
    const project = path.join(dir, 'Example.' + lang + 'proj');
    const file = path.join(dir, 'Example.' + lang);
    const cache = path.join(dir, 'cache');
    const worker = new BuildWorker();
    t.after(async () => {
        worker.dispose();
        await fs.rm(dir, { recursive: true, force: true });
    });
    await fs.writeFile(project, `<Project Sdk="ZeroCSharp.Sdk/0.22.0">
        <PropertyGroup><OutputType>${type}</OutputType>${targets}</PropertyGroup>
        ${lang === 'fs' ? '<ItemGroup><Compile Include="Example.fs"/></ItemGroup>' : ''}
        <Target Name="CheckProofMode" BeforeTargets="CoreCompile">
            <Error Condition="'$(ZeroBuildsNative)' != 'false'" Text="Native compilation enabled" />
        </Target>
    </Project>`);
    await fs.writeFile(file, text);
    const index = new WorkspaceIndex();
    assert.deepEqual((await index.update([project, file], true)).queue, [project]);
    const messages = [];
    const check = (options = {}) => checkProject({
        project, extension: path.resolve(__dirname, '..'), cache, worker,
        signal: AbortSignal.timeout(120000), timeout: 5,
        log: line => {
            messages.push(line);
            if (/error (?!PROVE)/i.test(line)) t.diagnostic(line);
        },
        ...options
    });
    return { check, file, messages };
}

test('Zero C# app checks a standalone NoAlloc attribute on disk and in the editor', async t => {
    const text = `public static class Example {
    [NoAlloc]
    public static int[] Make(int n) => new int[5];
    public static void Main() {}
}`;
    const { check, file } = await fixture(t, 'cs', 'Exe', '<ZeroTarget>wasm</ZeroTarget>', text);
    const result = await check();
    assert.deepEqual(result.counts, { failed: 1 });
    assert.equal(result.issues[0].runtime, 'Zero wasm');
    assert.equal(result.methods[0].target, 'Zero wasm');
    assert.equal(result.methods[0].proof.width, 32);
    assert.match(result.issues[0].message, /nint 32.*allocates: new array/);
    assert.equal(result.issues[0].file, file);
    assert.equal(result.issues[0].line, 2);
    const fixed = text.replace('new int[5]', 'null');
    const preview = await check({ snapshots: new Map([[file, fixed]]) });
    assert.equal(preview.timing.mode, 'warm');
    assert.deepEqual(preview.counts, { proved: 1 });
    assert.equal(await fs.readFile(file, 'utf8'), text);
    assert.deepEqual((await check({ worker: undefined })).issues, result.issues);
});

test('Zero F# library reports unsaved contracts and standalone NoAlloc in source', async t => {
    const text = `module Example
[<NoAlloc>]
let allocate (n: int) = [| n |]
`;
    const { check, file } = await fixture(t, 'fs', 'Library', '<ZeroTarget>c64</ZeroTarget>', text);
    const result = await check();
    assert.deepEqual(result.counts, { failed: 1 });
    assert.match(result.issues[0].message, /nint 32.*allocates: new array/);
    assert.equal(result.issues[0].line, 2);
    const edit = `module Example
open System.Diagnostics.Contracts
let next (n: int) =
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() > n)
    n
`;
    const preview = await check({ snapshots: new Map([[file, edit]]) });
    assert.deepEqual(preview.counts, { failed: 1 });
    assert.equal(preview.issues[0].file, file);
    assert.equal(preview.methods[0].file, file);
    assert.equal(preview.methods[0].target, 'Zero c64');
    const [group] = require('../codeLens').methodGroups(edit, true, preview.methods);
    assert.match(group.details, /Expression +L5 +Contract\.Result<int>\(\) > n\n +Values +0 > 0/);
    assert.ok(preview.methods[0].explanations[0].steps.some(s => s.detail === 'result = 0'));
    assert.equal(preview.issues[0].line, 4);
    assert.match(preview.issues[0].message, /nint 32.*breaks its Ensures.*n = 0 /);
    assert.equal(await fs.readFile(file, 'utf8'), text);
});

test('shared native IL uses each runtime once and the dotnet build keeps its own DLL', async t => {
    const { check, file, messages } = await fixture(t, 'cs', 'Exe',
        '<ZeroTargets>linux-x64;linux-arm64;win-x64;wasm;c64;cx16;pico2;r4;dotnet</ZeroTargets>',
        `using System.Diagnostics.Contracts;
public static class Example {
#if ZERO_DOTNET
    public static int Managed(int n) {
#else
    public static int Native(int n) {
#endif
        Contract.Ensures(Contract.Result<int>() > n);
        return n;
    }
    public static void Main() {}
}`);
    const { issues, counts } = await check();
    assert.deepEqual(counts, { failed: 7 });
    const variants = new Map([
        ['linux-x64, linux-arm64', 'ref'], ['win-x64', 'llp64'], ['c64', 'c64'],
        ['cx16', 'cx16'], ['wasm', 'wasm'], ['pico2, r4', 'arm'], ['dotnet', null]
    ]);
    for (const issue of issues) {
        const target = issue.runtime.slice('Zero '.length);
        assert.equal(issue.file, file);
        assert.equal(issue.line, 7);
        assert.ok(variants.has(target), target);
        const variant = variants.get(target);
        variants.delete(target);
        if (!variant) assert.match(issue.message, /^Managed /);
        else {
            assert.match(issue.message, ['ref', 'llp64'].includes(variant) ? /^Native \(nint 64\)/ : /^Native \(nint 32\)/);
            assert.ok(messages.some(m => m.includes('(' + issue.runtime + ',') &&
                m.includes(path.join(variant, 'System.Private.CoreLib.dll'))));
        }
    }
    assert.equal(variants.size, 0);
});

test('Zero dotnet checks implicit user constructors and excludes unrelated SDK constructors', async t => {
    const { check } = await fixture(t, 'cs', 'Exe', '<ZeroTargets>wasm;dotnet</ZeroTargets>',
        `using System.Diagnostics.Contracts;
public static class Example {
    public static void Main() { Contract.Requires(true); }
#if ZERO_DOTNET
#nullable enable
    public sealed class UserRecord { public string Unset; }
#endif
}`);
    const { issues } = await check();
    assert.equal(issues.length, 1);
    assert.equal(issues[0].runtime, 'Zero dotnet');
    assert.match(issues[0].message, /leaves non-null field Example\/UserRecord::Unset null/);
});

for (const [language, source] of [
    ['cs', `sealed class NoEscapeAttribute : System.Attribute {}
public static class Example {
    [NoEscape]
    public static string Keep(Arena arena) {
        unsafe {
            using var scope = arena.OpenObjectScope();
            return new string('x', 3);
        }
    }
}`],
    ['fs', `module Example
type NoEscapeAttribute() = inherit System.Attribute()
[<NoEscape>]
let keep (arena: Arena) =
    use scope = arena.OpenObjectScope()
    new System.String('x', 3)
`]
]) {
    test('Zero ' + language + ' discovers NoEscape and rechecks an unsaved CopyOut', async t => {
        const { check, file } = await fixture(t, language, 'Library', '<ZeroTarget>wasm</ZeroTarget>', source);
        const result = await check();
        assert.deepEqual(result.counts, { failed: 1 });
        assert.equal(result.issues[0].file, file);
        assert.match(result.issues[0].message, /\[NoEscape\] possible arena escape through the return value/);
        const edit = source.replace(/new (?:System\.String|string)\('x', 3\)/, 'scope.CopyOut($&)');
        const fixed = await check({ snapshots: new Map([[file, edit]]) });
        assert.deepEqual(fixed.counts, { proved: 1 });
        assert.equal(await fs.readFile(file, 'utf8'), source);
    });
}

test('Zero C# shows the compiler expression and model for the wasm target', async t => {
    const code = `using System.Diagnostics.Contracts;
public static class Example {
    public static int Next(int n) {
        Contract.Requires(n == 7);
        Contract.Ensures(Contract.Result<int>() > n);
        return n;
    }
}`;
    const { check } = await fixture(t, 'cs', 'Library', '<ZeroTarget>wasm</ZeroTarget>', code);
    const { methods } = await check();
    const [group] = require('../codeLens').methodGroups(code, false, methods);
    assert.match(group.details, /Zero wasm · nint 32/);
    assert.match(group.details, /Expression +L5 +Contract\.Result<int>\(\) > n\n +Values +7 > 7/);
    assert.match(group.details, /7 > 7 → false/);
});

test('Zero F# offers Unquote only for the managed build of a shared spec', async t => {
    const code = `module Example
type ProveAttribute() = inherit System.Attribute()
[<Prove>]
let positive (n: int) =
    n > 0`;
    const { check } = await fixture(t, 'fs', 'Library', '<ZeroTargets>c64;dotnet</ZeroTargets>', code);
    const { methods } = await check();
    const { testCall, sourceModule } = require('../unquote');
    const specs = methods.filter(m => m.name === 'positive');
    assert.deepEqual(specs.map(m => m.target).sort(), ['Zero c64', 'Zero dotnet']);
    for (const m of specs) {
        assert.match(m.result, /returns false/);
        const [e] = m.explanations;
        assert.equal(e.arguments[0].value, '0');
        assert.equal(testCall(code.split('\n')[3], m, e, sourceModule(code.split('\n'), 3)),
            m.target === 'Zero dotnet' ? 'global.Example.positive 0' : undefined);
    }
});
