'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs/promises');
const os = require('node:os');
const path = require('node:path');
const { WorkspaceIndex, policyWatchers, discover, ignored } = require('../workspace');
const { parseReport, projectTrustFile } = require('../check');

test('startup and periodic discovery avoid VS Code recursive search', async () => {
    const manifest = require('../package.json');
    assert.ok(!manifest.activationEvents.some(event => event.startsWith('workspaceContains:')));
    assert.doesNotMatch(await fs.readFile(require.resolve('../extension'), 'utf8'), /\bfindFiles\b/);
});

test('standalone contract markers each select a project for proof', async t => {
    const root = await fs.mkdtemp(path.join(os.tmpdir(), 'prove-markers-'));
    t.after(() => fs.rm(root, { recursive: true, force: true }));
    const project = path.join(root, 'Demo.csproj'), source = path.join(root, 'Demo.cs');
    await fs.writeFile(project, '<Project/>');
    await fs.copyFile(path.join(__dirname, '../../annotations/Prove.cs'), source);
    assert.deepEqual((await new WorkspaceIndex().update([project, source], true)).queue, []);
    for (const marker of ['Contract.EndContractBlock()', 'Prove . Modifies(a, 0, 1)', 'Prove . ReadOnly(a)',
        'Prove.ReadOnly<int>(a)', 'Prove.EnsuresPermutation(a)',
        '[StateMachine(nameof(Apply), nameof(Initial))]', '[<StateMachine(nameof apply, nameof initial)>]',
        '[<Aggregate(nameof decide, nameof fold, nameof initial)>]',
        '[Trusted]', '[<Trusted>]', '[AssumeContract("External::Lookup")]',
        '[CheckOwnership]', '[<CheckOwnership>]',
        '[BorrowedReceiver]', '[<BorrowedReceiver>]', '[AssumeBorrowedReceiver(typeof(ICfg), nameof(ICfg.Get))]',
        '[Owned]', '[OwnedElements]', '[Borrowed]', '[BorrowedMut]', '[return: Owned]',
        '[return: BorrowedFrom(nameof(data))]', '[return: global::BorrowedMutFromAttribute(nameof(data))]',
        '[<Borrowed>]', '[<return: BorrowedMutFrom(nameof data)>]', '[Other, BorrowedMut]',
        '[ConcurrentProve]', '[<ConcurrentProve>]', '[global::ConcurrentProveAttribute]',
        '[Throws(typeof(ArgumentException))]', '[<Throws(typeof<ArgumentException>)>]',
        '[MustThrow(typeof(ArgumentException))]', '[<MustThrow(typeof<ArgumentException>)>]',
        '[NoThrow]', '[<NoThrow>]', '[NoOverflow]', '[<NoOverflow>]', '[EquivalentTo(nameof(Half))]', '[<EquivalentTo(nameof half)>]', '[Deterministic]', '[<Deterministic>]',
        '[NoEscape]', '[<NoEscape>]', '[global::NoEscapeAttribute]', '[<Other; NoEscape>]']) {
        await fs.writeFile(source, `// ${marker}\nconst string text = "${marker}";`);
        assert.deepEqual((await new WorkspaceIndex().update([project, source], true)).queue, []);
        await fs.writeFile(source, marker + ';');
        assert.deepEqual((await new WorkspaceIndex().update([project, source], true)).queue, [project], marker);
    }
});

test('ReadOnly alone selects the owning C# or F# project', async t => {
    const root = await fs.mkdtemp(path.join(os.tmpdir(), 'prove-frame-'));
    t.after(() => fs.rm(root, { recursive: true, force: true }));
    const projects = ['Demo.csproj', 'Demo.fsproj'].map(name => path.join(root, name));
    for (const project of projects) await fs.writeFile(project, '<Project/>');
    for (const [project, code] of [
        [projects[0], 'class C { void Read(int[] a) { Prove.ReadOnly(a); } }'],
        [projects[1], 'module Demo\nlet read (a: int[]) =\n    Prove.ReadOnly(a)\n    a.Length']
    ]) {
        const source = project.slice(0, -4);
        await fs.writeFile(source, code);
        assert.deepEqual((await new WorkspaceIndex().update([...projects, source], true)).queue, [project]);
    }
});

test('prune nested worktrees before reading, but allow an explicitly opened checkout', async t => {
    const root = await fs.mkdtemp(path.join(os.tmpdir(), 'prove-discover-'));
    t.after(() => fs.rm(root, { recursive: true, force: true }));
    const project = async dir => {
        const folder = path.join(root, dir);
        await fs.mkdir(folder, { recursive: true });
        await fs.writeFile(path.join(folder, 'Lib.csproj'), '<Project/>');
        await fs.writeFile(path.join(folder, 'Lib.cs'), 'Contract.Requires(false);');
        return folder;
    };
    await fs.writeFile(path.join(root, 'Repo.slnx'), '<Solution/>');
    const main = await project('src');
    const checkout = await project('.Codex/worktrees/foo');
    for (const folder of ['.claude/worktrees/bar', '.worktrees/copy', 'obj', 'bin', '.git', 'artifacts', 'node_modules']) {
        await project(folder);
        assert.ok(ignored.test(folder + '/Lib.cs'));
    }
    assert.ok(ignored.test('nested\\.CODEX\\worktrees\\sample\\Directory.Build.props'));
    assert.ok(!ignored.test('src/Lib.cs'));
    await fs.symlink(checkout, path.join(root, 'linked'), 'junction');
    const readdir = fs.readdir;
    const visited = [];
    t.mock.method(fs, 'readdir', (dir, options) => {
        visited.push(dir);
        return readdir(dir, options);
    });
    const index = new WorkspaceIndex(), selected = new Set();
    const scan = async roots => index.update(await discover(roots, selected), true);
    assert.deepEqual((await scan([root])).queue, [path.join(main, 'Lib.csproj')]);
    assert.deepEqual(visited, [root, main]);
    assert.deepEqual((await scan([root])).queue, []);
    assert.deepEqual((await scan([root, checkout])).queue, [path.join(checkout, 'Lib.csproj')]);
    assert.deepEqual((await scan([root])).removed, [path.join(checkout, 'Lib.csproj')]);
});

test('unrelated folders stay idle until selected and a cancelled scan stops at the root', async t => {
    const root = await fs.mkdtemp(path.join(os.tmpdir(), 'prove-idle-'));
    t.after(() => fs.rm(root, { recursive: true, force: true }));
    const dir = path.join(root, 'nested');
    await fs.mkdir(dir);
    const files = ['App.fsproj', 'App.fs', 'Lib.fsi', '.editorconfig', 'Directory.Build.targets', 'global.json'];
    for (const file of [...files, 'README.md']) await fs.writeFile(path.join(dir, file), '');
    const selected = new Set();
    assert.deepEqual(await discover([root], selected), []);
    assert.equal(selected.size, 0);
    selected.add(root);
    let passes = 0;
    assert.deepEqual(await discover([root], selected, undefined, () => ++passes > 1), []);
    assert.deepEqual(new Set(await discover([root], selected)), new Set(files.map(f => path.join(dir, f))));
});

test('MSBuild report retains distinct failures at their PDB locations', async () => {
    const project = path.resolve('Specs.csproj');
    const report = await fs.readFile(path.join(__dirname, '../../tests/diagnostics.expected'), 'utf8');
    const issues = parseReport(report, project);
    assert.equal(issues.length, report.match(/: error PROVE001:/g).length);
    const same = issues.filter(d => d.line === 50 && d.column === 37);
    assert.equal(same.length, 2);
    assert.match(same[0].message, /breaks the Requires.*when x = 0/);
    assert.equal(same[0].warning, false);
    assert.equal(issues[0].file, path.resolve('tests/diagnostics/Failures.cs'));
});

test('a skipped proof is a warning even when the other proofs fail', () => {
    const issues = parseReport([
        'Check.cs(5,9): error PROVE001: Unsupported (nint 64): skipped: unsupported call',
        'Check.cs(9,9): error PROVE001: Next (nint 64): breaks its Ensures'
    ].join('\n'), path.resolve('Specs.csproj'));
    assert.deepEqual(issues.map(issue => issue.warning), [true, false]);
});

test('project diagnostics and paths containing spaces, parentheses and colons', () => {
    const project = path.resolve('Specs.fsproj');
    const file = path.resolve('Source (1)', 'Check.fs');
    const issues = parseReport([
        file + '(1,2): error PROVE001: incorrect: value',
        'Specs: error PROVE001: missing PDB',
        'prove: error PROVE002: z3 not found',
        'prove: error PROVE003: no specs'
    ].join('\r\n'), project);
    assert.equal(issues[0].file, file);
    assert.equal(issues[0].message, 'incorrect: value');
    assert.deepEqual(issues.slice(1).map(d => d.file), [project, project, project]);
    assert.deepEqual(issues.map(d => d.warning), [false, false, false, true]);
});

test('discovery checks only affected projects and removes stale results', async t => {
    const dir = await fs.mkdtemp(path.join(os.tmpdir(), 'prove-index-'));
    t.after(() => fs.rm(dir, { recursive: true, force: true }));
    const index = new WorkspaceIndex();
    const file = async (name, text) => {
        const full = path.join(dir, name);
        await fs.mkdir(path.dirname(full), { recursive: true });
        await fs.writeFile(full, text);
        return full;
    };
    const cs = await file('CS/App.csproj', '<Project/>');
    const fsharp = await file('FS/Specs.fsproj', '<Project/>');
    const contract = await file('CS/nested/A.cs', 'Contract.Ensures(true);');
    const helper = await file('CS/B.cs', 'int i;');
    const spec = await file('FS/Specs.fs', '[<Prove>] let test () = true');
    const plain = await file('Plain/Lib.csproj', '<Project/>');
    const comment = await file('Plain/Comment.cs', 'string msg = "no [Prove]"; // Contract.Requires(true);');
    const files = [cs, fsharp, contract, helper, spec, plain, comment];
    assert.deepEqual(new Set((await index.update(files, true)).queue), new Set([cs, fsharp]));
    assert.deepEqual((await index.update(files, true)).queue, []);
    await file('CS/B.cs', 'int changed;');
    assert.deepEqual((await index.update([helper])).queue, [cs]);
    index.inputs.set(fsharp, new Set([helper]));
    assert.equal(index.preferred(helper), cs);
    assert.equal(index.preferred(fsharp), fsharp);
    const shared = path.join(dir, 'Shared', 'Linked.fs');
    index.inputs.get(fsharp).add(shared);
    assert.equal(index.preferred(shared), fsharp);
    assert.ok(index.affects(fsharp, helper));
    assert.ok(index.affects(fsharp, path.join(dir, 'Directory.Build.props')));
    assert.ok(index.affects(fsharp, path.join(dir, 'global.json')));
    assert.ok(!index.affects(fsharp, contract));
    await file('CS/B.cs', 'bool changed;');
    assert.deepEqual(new Set((await index.update(files, true)).queue), new Set([cs, fsharp]));
    await fs.unlink(contract);
    assert.deepEqual((await index.update([contract])).removed, [cs]);
    await file('Plain/Comment.cs', '[ProveFails] bool P() => false;');
    assert.deepEqual((await index.update([comment])).queue, [plain]);
    assert.deepEqual((await index.update([spec, fsharp], true)).removed, [plain]);
});

test('Pure markers and the optional F# convention select projects independently', async t => {
    const dir = await fs.mkdtemp(path.join(os.tmpdir(), 'prove-pure-'));
    t.after(() => fs.rm(dir, { recursive: true, force: true }));
    const projects = ['A.csproj', 'B.fsproj'].map(name => path.join(dir, name));
    const sources = ['A.cs', 'B.fs'].map(name => path.join(dir, name));
    const files = [...projects, ...sources];
    for (const file of files) await fs.writeFile(file, '');
    const index = new WorkspaceIndex();
    assert.deepEqual((await index.update(files, true)).queue, []);
    index.fsharpPurity = true;
    assert.deepEqual((await index.update(files, true, true)).queue, [projects[1]]);
    index.fsharpPurity = false;
    assert.deepEqual((await index.update(files, true, true)).removed, [projects[1]]);
    await fs.writeFile(sources[0], '[Obsolete, System.Diagnostics.Contracts.PureAttribute] int Read() => 0;');
    await fs.writeFile(sources[1], '[<Pure>] let f () = 0');
    assert.deepEqual(new Set((await index.update(files, true)).queue), new Set(projects));
});

test('an unsaved first contract is discovered and discard restores the disk index', async t => {
    const dir = await fs.mkdtemp(path.join(os.tmpdir(), 'unsaved-'));
    t.after(() => fs.rm(dir, { recursive: true, force: true }));
    const project = path.join(dir, 'App.csproj'), file = path.join(dir, 'App.cs');
    await fs.writeFile(project, '<Project/>');
    await fs.writeFile(file, 'class App {}');
    const index = new WorkspaceIndex();
    const dirty = new Map([[file, { version: 3, getText: () => 'Contract.Ensures(false);' }]]);
    assert.deepEqual((await index.update([project, file], true)).queue, []);
    assert.deepEqual((await index.update([file], false, false, undefined, dirty)).queue, [project]);
    assert.deepEqual((await index.update([file, project], true, false, undefined, dirty)).queue, []);
    assert.deepEqual((await index.update([file], false)).removed, [project]);
});

test('standard argument guards alone select a project', async t => {
    const dir = await fs.mkdtemp(path.join(os.tmpdir(), 'prove-guards-'));
    t.after(() => fs.rm(dir, { recursive: true, force: true }));
    const project = path.join(dir, 'App.csproj'), file = path.join(dir, 'App.cs');
    await fs.writeFile(project, '<Project/>');
    for (const guard of ['ArgumentNullException.ThrowIfNull', 'ArgumentException.ThrowIfNullOrEmpty',
        'ArgumentOutOfRangeException.ThrowIfNegative', 'ArgumentOutOfRangeException.ThrowIfZero']) {
        const index = new WorkspaceIndex();
        await fs.writeFile(file, '// ' + guard + '(x);');
        assert.deepEqual((await index.update([project, file], true)).queue, []);
        await fs.writeFile(file, 'System.' + guard + '(x);');
        assert.deepEqual((await index.update([project, file], true)).queue, [project]);
    }
});

test('inference selects unannotated C# and F# projects only while enabled', async t => {
    const root = await fs.mkdtemp(path.join(os.tmpdir(), 'prove-infer-'));
    t.after(() => fs.rm(root, { recursive: true, force: true }));
    const projects = ['Lib.csproj', 'App.fsproj'].map(name => path.join(root, name));
    for (const file of projects) await fs.writeFile(file, '<Project/>');
    const index = new WorkspaceIndex();
    assert.deepEqual((await index.update(projects, true, true)).queue, []);
    index.inferContracts = true;
    assert.deepEqual(new Set((await index.update(projects, true, true)).queue), new Set(projects));
    index.inferContracts = false;
    assert.deepEqual(new Set((await index.update(projects, true, true)).removed), new Set(projects));
});

test('MSBuild reports distinguish contradictory F# assumptions from warnings', async () => {
    const report = await fs.readFile(path.join(__dirname, '../../tests/vacuity-fsharp.expected'), 'utf8');
    const issues = parseReport(report, path.resolve('Specs.fsproj'));
    assert.deepEqual(issues.map(d => [d.code, d.warning, d.line, d.column]), [
        ['PROVE004', false, 6, 4], ['PROVE004', false, 12, 4],
        ['PROVE005', true, 18, 4], ['PROVE006', true, 19, 18]
    ]);
});

test('adding or removing a trust file rechecks the project', async t => {
    const root = await fs.mkdtemp(path.join(os.tmpdir(), 'prove-trust-'));
    t.after(() => fs.rm(root, { recursive: true, force: true }));
    const project = path.join(root, 'Demo.csproj'), policy = path.join(root, 'dotnet-prove.json');
    await fs.writeFile(project, '<Project>CONTRACTS_FULL</Project>');
    const index = new WorkspaceIndex();
    await index.update([project], true);
    await fs.writeFile(policy, '{"trust":[]}');
    const files = await discover([root], new Set());
    assert.ok(files.includes(policy));
    assert.deepEqual((await index.update(files, true)).queue, [project]);
    await fs.unlink(policy);
    assert.deepEqual((await index.update([policy], false)).queue, [project]);
});

test('editor selects the closest project policy without crossing a worktree boundary', async t => {
    const parent = await fs.mkdtemp(path.join(os.tmpdir(), 'prove-policy-'));
    t.after(() => fs.rm(parent, { recursive: true, force: true }));
    const root = path.join(parent, 'repo'), project = path.join(root, 'app');
    await fs.mkdir(project, { recursive: true });
    await fs.writeFile(path.join(root, '.git'), 'gitdir: somewhere');
    const policy = dir => path.join(dir, 'dotnet-prove.json');
    await fs.writeFile(policy(parent), '{}');
    assert.equal(await projectTrustFile(project), 'none');
    await fs.writeFile(policy(root), '{}');
    assert.equal(await projectTrustFile(project), policy(root));
    await fs.writeFile(policy(project), '{}');
    assert.equal(await projectTrustFile(project), policy(project));
});

test('a root policy selects projects in subdirectories for discovery', async t => {
    const root = await fs.mkdtemp(path.join(os.tmpdir(), 'prove-root-policy-'));
    t.after(() => fs.rm(root, { recursive: true, force: true }));
    const project = path.join(root, 'app', 'Demo.csproj');
    await fs.mkdir(path.dirname(project));
    await fs.writeFile(project, '<Project>CONTRACTS_FULL</Project>');
    assert.deepEqual(await discover([root], new Set()), []);
    await fs.writeFile(path.join(root, 'dotnet-prove.json'), '{"trust":[]}');
    const files = await discover([root], new Set());
    assert.deepEqual((await new WorkspaceIndex().update(files, true)).queue, [project]);
});

test('projects share watchers for missing and existing policies above the workspace', async t => {
    const root = await fs.mkdtemp(path.join(os.tmpdir(), 'prove-above-'));
    t.after(() => fs.rm(root, { recursive: true, force: true }));
    const app = path.join(root, 'src', 'app');
    await fs.mkdir(app, { recursive: true });
    await fs.mkdir(path.join(root, '.git'));
    const policy = dir => path.join(dir, 'dotnet-prove.json');
    const watched = new Map(), events = [];
    const watchers = policyWatchers({
        Uri: { file: file => file },
        RelativePattern: class { constructor(dir, name) { this.file = path.join(dir, name); } },
        workspace: {
            getWorkspaceFolder: file => path.dirname(file) === app,
            createFileSystemWatcher({ file }) {
                assert.ok(!watched.has(file));
                const handlers = {};
                watched.set(file, handlers);
                return {
                    onDidCreate(fn) { handlers.create = fn; },
                    onDidChange(fn) { handlers.change = fn; },
                    onDidDelete(fn) { handlers.delete = fn; },
                    dispose() { watched.delete(file); }
                };
            }
        }
    }, projects => events.push([...projects]));
    t.after(() => watchers.dispose());
    const select = name => projectTrustFile(app, file => watchers.watch(name, file));
    assert.equal(await select('A'), 'none');
    await fs.writeFile(policy(root), '{"trust":[]}');
    watched.get(policy(root)).create();
    assert.equal(await select('B'), policy(root));
    assert.deepEqual([...watched.keys()], [policy(path.dirname(app)), policy(root)]);
    watched.get(policy(root)).change();
    watchers.remove('A');
    await fs.unlink(policy(root));
    watched.get(policy(root)).delete();
    assert.deepEqual(events, [['A'], ['A', 'B'], ['B']]);
    assert.equal(await select('B'), 'none');
    watchers.remove('B');
    assert.equal(watched.size, 0);
});

test('a policy edit leaves siblings and projects with a nearer policy alone', async t => {
    const root = await fs.mkdtemp(path.join(os.tmpdir(), 'prove-scoped-'));
    t.after(() => fs.rm(root, { recursive: true, force: true }));
    const projects = ['A', 'A/child', 'B'].map(dir => path.join(root, dir, 'Demo.csproj'));
    for (const project of projects) {
        await fs.mkdir(path.dirname(project), { recursive: true });
        await fs.writeFile(project, '<Project>CONTRACTS_FULL</Project>');
    }
    const policy = project => path.join(path.dirname(project), 'dotnet-prove.json');
    const [a, child, b] = projects;
    await fs.writeFile(policy(child), '{"trust":[]}');
    const index = new WorkspaceIndex();
    await index.update([...projects, policy(child)], true);
    assert.ok(index.affects(a, policy(a)));
    assert.ok(!index.affects(child, policy(a)));
    assert.ok(!index.affects(b, policy(a)));
    await fs.writeFile(policy(a), '{}');
    assert.deepEqual((await index.update([policy(a)], false)).queue, [a]);
    await fs.writeFile(policy(a), '{"trust":[]}');
    assert.deepEqual((await index.update([policy(a)], false)).queue, [a]);
    await fs.unlink(policy(a));
    assert.deepEqual((await index.update([policy(a)], false)).queue, [a]);
});
