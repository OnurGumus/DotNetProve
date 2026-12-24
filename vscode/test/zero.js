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

test('Zero C# Catch.Run keeps ref writes and the default out value on recovery', async t => {
    const { check } = await fixture(t, 'cs', 'Exe', '<ZeroTargets>linux-x64;wasm;dotnet</ZeroTargets>',
        `using System;
sealed class ProveAttribute : Attribute {}
public static class Example {
    public static void Main() {}
    [Prove] static bool Divide(int n) {
        var error = Catch.Run(() => 100 / n, out int value);
        return n == 0 ? error is DivideByZeroException && value == 0
                      : error == null && value == 100 / n;
    }
    [Prove] static bool Change(int n) {
        var error = Catch.Run(ref n, static (ref int i) => { i = 42; throw new ArgumentException(); });
        return error is ArgumentException && n == 42;
    }
}`);
    const { counts, issues } = await check();
    assert.deepEqual(counts, { proved: 4, failed: 2 });
    assert.ok(issues.every(i => i.runtime === 'Zero wasm'));
    assert.ok(issues.some(i => /cannot recover System.DivideByZeroException .* when n = 0 /.test(i.message)));
    assert.ok(issues.some(i => /cannot recover System.ArgumentException /.test(i.message)));
});

test('Zero F# Catch.Run identifies the SDK callback in native and managed builds', async t => {
    const { check } = await fixture(t, 'fs', 'Library', '<ZeroTargets>linux-x64;dotnet</ZeroTargets>',
        `module Example
open System
type ProveAttribute() = inherit Attribute()
[<Prove>]
let capture (n: int) =
    let error = Catch.Run(Action(fun () -> if n < 0 then raise (ArgumentException())))
    (not (isNull error)) = (n < 0)
[<Prove>]
let wrong (n: int) =
    let error = Catch.Run(Action(fun () -> if n = 19 then raise (ArgumentException())))
    isNull error`);
    const { counts, issues } = await check();
    assert.deepEqual(counts, { proved: 2, failed: 2 });
    assert.ok(issues.every(i => /returns false .* when n = 19 /.test(i.message)));
});

test('Zero C# Catch.RunAsync recovers factory throws and faults after yield', async t => {
    const { check } = await fixture(t, 'cs', 'Exe', '<ZeroTargets>linux-x64;wasm;dotnet</ZeroTargets>',
        `using System;
using System.Threading.Tasks;
sealed class ProveAttribute : Attribute {}
public static class Example {
    public static void Main() {}
    static async Task Later(int n) {
        await Task.Yield();
        if (n == 19) throw new ArgumentException();
    }
    [Prove] static bool Ready() =>
        Catch.RunAsync(static () => Task.CompletedTask).GetAwaiter().GetResult() == null;
    [Prove] static bool Early() =>
        Catch.RunAsync(static () => throw new ArgumentException()).Result is ArgumentException;
    [Prove] static async Task<bool> Late(int n) {
        var error = await Catch.RunAsync(() => Later(n));
        return (error is ArgumentException) == (n == 19);
    }
    [Prove] static async Task<bool> Wrong(int n) =>
        await Catch.RunAsync(() => Later(n)) == null;
}`);
    const { counts, issues } = await check();
    assert.deepEqual(counts, { proved: 7, failed: 5 });
    for (const issue of issues) {
        if (issue.runtime !== 'Zero wasm') assert.match(issue.message, /Wrong .*returns false .* when n = 19 /);
        else if (issue.message.startsWith('Early ')) assert.match(issue.message, /cannot recover System.ArgumentException on WebAssembly/);
        else assert.match(issue.message, /cannot suspend at Task.Yield on WebAssembly/);
    }
});

test('Zero F# Catch.RunAsync follows task builder continuations', async t => {
    const { check } = await fixture(t, 'fs', 'Library', '<ZeroTargets>linux-x64;dotnet</ZeroTargets>',
        `module Example
open System
open System.Threading.Tasks
type ProveAttribute() = inherit Attribute()
let later (n: int) = task {
    do! Task.Yield()
    if n = 19 then raise (ArgumentException())
}
[<Prove>]
let late (n: int) = task {
    let! (error: exn) = Catch.RunAsync(fun () -> later n :> Task)
    return (error :? ArgumentException) = (n = 19)
}
[<Prove>]
let wrong (n: int) = task {
    let! (error: exn) = Catch.RunAsync(fun () -> later n :> Task)
    return isNull error
}`);
    const { counts, issues } = await check();
    assert.deepEqual(counts, { proved: 2, failed: 2 });
    assert.ok(issues.every(i => /wrong .*returns false .* when n = 19 /.test(i.message)));
});

test('Zero C# cancellation distinguishes returning a canceled task from awaiting it', async t => {
    const { check } = await fixture(t, 'cs', 'Exe', '<ZeroTargets>linux-x64;wasm;dotnet</ZeroTargets>',
        `using System;
using System.Threading;
using System.Threading.Tasks;
sealed class ProveAttribute : Attribute {}
public static class Example {
    public static void Main() {}
    [Prove] static bool Already() =>
        Catch.RunAsync(static () => Task.FromCanceled(new CancellationToken(true))).Result is TaskCanceledException;
    [Prove] static bool Reawait() =>
        Catch.RunAsync(async () => { await Task.FromCanceled(new CancellationToken(true)); }).Result is TaskCanceledException;
    [Prove] static bool Requested(bool cancel) {
        var token = new CancellationToken(cancel);
        var error = Catch.RunAsync(() => { token.ThrowIfCancellationRequested(); return Task.CompletedTask; }).Result;
#if ZERO_DOTNET
        if (error is SystemException) return false;
#endif
        return (error is OperationCanceledException) == cancel && !(error is TaskCanceledException);
    }
}`);
    const { counts, issues } = await check();
    assert.deepEqual(counts, { proved: 7, failed: 2 });
    assert.ok(issues.every(i => i.runtime === 'Zero wasm'));
    assert.ok(issues.some(i => /cannot recover System.Threading.Tasks.TaskCanceledException on WebAssembly/.test(i.message)));
    assert.match(issues.find(i => i.message.startsWith('Requested ')).message,
        /cannot recover System.OperationCanceledException on WebAssembly .*when cancel = true/);
});

test('Zero F# cancellation handles a fixed token after yield and a canceled task', async t => {
    const { check } = await fixture(t, 'fs', 'Library', '<ZeroTargets>linux-x64;wasm;dotnet</ZeroTargets>',
        `module Example
open System
open System.Threading
open System.Threading.Tasks
type ProveAttribute() = inherit Attribute()
let later (cancel: bool) = task {
    do! Task.Yield()
    CancellationToken(cancel).ThrowIfCancellationRequested()
}
[<Prove>]
let late (cancel: bool) = task {
    let! (error: exn) = Catch.RunAsync(fun () -> later cancel :> Task)
    return (error :? OperationCanceledException) = cancel
}
[<Prove>]
let already () =
    Catch.RunAsync(fun () -> Task.FromCanceled(CancellationToken(true))).Result :? TaskCanceledException
let reawaitTask () = task {
    do! Task.FromCanceled(CancellationToken(true))
}
[<Prove>]
let reawait () =
    Catch.RunAsync(fun () -> reawaitTask () :> Task).Result :? TaskCanceledException`);
    const { counts, issues } = await check();
    assert.deepEqual(counts, { proved: 7, failed: 2 });
    assert.ok(issues.every(i => i.runtime === 'Zero wasm'));
    assert.ok(issues.some(i => /cannot suspend at Task.Yield on WebAssembly/.test(i.message)));
    assert.ok(issues.some(i => /cannot recover System.Threading.Tasks.TaskCanceledException on WebAssembly/.test(i.message)));
});

test('Zero F# task entry conditions determine whether the spec has any inputs', async t => {
    const { check, messages } = await fixture(t, 'fs', 'Library', '<ZeroTargets>linux-x64;dotnet</ZeroTargets>',
        `namespace global
open System
open System.Threading.Tasks
type ProveAttribute() = inherit Attribute()
type Prove =
    static member Assume(condition: bool) = if not condition then raise (ArgumentException())
module Cases =
    [<Prove>]
    let impossible () = task {
        Prove.Assume(false)
        do! Task.Yield()
        return false
    }
    [<Prove>]
    let possible (n: int) = task {
        Prove.Assume(n > 0)
        do! Task.Yield()
        return n > 0
    }`);
    const { counts, issues } = await check();
    // The generated task closure leaves the origin of Assume uncertain on both targets.
    assert.deepEqual(counts, { conditional: 2, failed: 2 });
    const conditional = messages.join('\n').match(/^ok\s+possible .*conditional on the Assume .*possibly inlined from a helper/gm);
    assert.equal(conditional?.length, 2);
    assert.equal(issues.length, 2);
    assert.ok(issues.every(i => i.code === 'PROVE004' && /impossible .*contradictory preconditions/.test(i.message)));
});

test('Zero C# detects empty task domains through capture setup and resume switches', async t => {
    const { check } = await fixture(t, 'cs', 'Exe', '<ZeroTargets>linux-x64;dotnet</ZeroTargets>',
        `using System;
using System.Threading.Tasks;
sealed class ProveAttribute : Attribute {}
static class Prove { public static void Assume(bool condition) {} }
public static class Example {
    public static void Main() {}
    [Prove] static async Task<bool> Captured(int n) {
        Prove.Assume(n == 0);
        Prove.Assume(n != 0);
        return await Catch.RunAsync(() => {
            if (n == 0) throw new ArgumentException();
            return Task.CompletedTask;
        }) == null;
    }
    [Prove] static async Task<bool> SeveralAwaits() {
        Prove.Assume(false);
        await Task.Yield();
        await Task.Yield();
        await Task.Yield();
        return false;
    }
}`);
    const { counts, issues } = await check();
    assert.deepEqual(counts, { failed: 4 });
    assert.ok(issues.every(i => i.code === 'PROVE004'));
    assert.deepEqual(issues.map(i => i.line).sort((a, b) => a - b), [8, 8, 15, 15]);
});
