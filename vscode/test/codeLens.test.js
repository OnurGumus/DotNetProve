'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { methodGroups, proofLenses } = require('../codeLens');
const { parseReport } = require('../check');

const source = [
    'class Ops {',
    '    int Next(int n)',
    '    {',
    '        // Next(n) is mentioned here too',
    '        Contract.Requires(n >= 0);',
    '        return n + 1;',
    '    }',
    '    int Next(string n) => n.Length;',
    '}'
].join('\n');
function method(result, ok = false, target = 'net10.0') {
    return { line: 4, name: 'Next', project: 'Project.csproj', ms: 6, result, target,
        proof: { ok, width: 64, method: 'Ops::Next(Int32)Int32' } };
}

test('C# declarations keep overloads separate and ignore missing or unsafe positions', () => {
    const row = method('proved', true);
    const groups = methodGroups(source, false, [
        row, { ...row, line: 7, proof: { ...row.proof, method: 'Ops::Next(String)Int32' } },
        { ...row, line: 80 }, { ...row, name: '<helper>b__0' }, { ...row, line: 8, name: 'missing' }
    ]);
    assert.deepEqual(groups.map(g => g.line), [1, 7]);
    assert.equal(groups[0].title, '✓ Proven · 6 ms');
    assert.match(groups[1].details, /Next\(String\)/);
});

test('failure wins across targets and the details retain each width, outcome and time', () => {
    const pass = method('proved', true);
    const fail = method('breaks its Ensures (IL_1) at Ops::Next when n = 7 (0x7)', false, 'Zero wasm');
    fail.proof.width = 32;
    const [group] = methodGroups(source, false, [pass, fail]);
    assert.equal(group.title, '✗ Failed · n = 7 · 2 checks');
    assert.match(group.details, /Zero wasm · nint 32 · 6 ms/);
    assert.match(group.details, /net10.0 · nint 64 · 6 ms/);
    assert.match(group.details, /n = 7 \(0x7\)/);
    assert.equal(methodGroups(source, false, [fail], false)[0].title, '✗ Failed');
    assert.equal(methodGroups(source, false, [pass, pass])[0].title, '✓ Proven · 12 ms · 2 checks');
});

test('F# declarations and incomplete or expected outcomes never display a full proof', () => {
    const text = 'module M\nlet inline next (n:int) =\n    Contract.Requires(n >= 0)\n    n + 1';
    for (const [result, ok, title] of [
        ['skipped: unsupported', false, 'Skipped · unsupported'],
        ['relies on the contract of A', false, 'Undecided · unproved dependency'],
        ['breaks its Ensures: z3 says unknown', false, 'Undecided · solver returned unknown'],
        ['proved for spans up to 16 items', true, 'Bounded · spans up to 16'],
        ['fails, as it must: test', true, 'Expected outcome'],
        ['z3 failed: exit 1', false, 'Check error']
    ]) {
        const [group] = methodGroups(text, true, [{ ...method(result, ok), name: 'next', line: 2 }]);
        assert.equal(group.line, 1);
        assert.equal(group.title, title);
    }
});

test('a conditional target prevents a full proof lens across targets', () => {
    const methods = [method('proved', true)];
    const row = { name: 'Next', method: 'Ops::Next(Int32)Int32', file: 'Ops.cs', line: 5, width: 32,
        ok: true, proved: false, result: 'proved (assuming Supplier 1.0.0.0 = SupplierModel.dll)' };
    parseReport('PROVE_EDITOR ' + JSON.stringify(row), '/app/Demo.csproj', [], 'key', methods);
    const [group] = methodGroups(source, false, methods);
    assert.equal(group.title, 'Conditional · 2 checks');
    assert.match(group.details, /assuming Supplier/);
    // The explicit flag still wins if the display text loses its suffix.
    methods[1].result = 'proved';
    assert.equal(methodGroups(source, false, methods)[0].title, 'Conditional · 2 checks');
});

test('opaque helpers are named once across widths with full assumptions on hover', () => {
    const prefix = 'proved (with the contracts of My.Long.Rules::isOld) (conditional on pure, total, deterministic ';
    const hash = 'My.Long.Rules::hash(String)String';
    const first = method(prefix + hash + ')', true);
    const second = method(prefix + hash + ', Other::zone(Int32,Boolean)Int32) (conditional on an Assume)', true);
    second.proof.width = 32;
    assert.equal(methodGroups(source, false, [first])[0].title, 'Conditional · assumes hash');
    const [group] = methodGroups(source, false, [first, second]);
    assert.equal(group.title, 'Conditional · assumes hash, zone · 2 checks');
    assert.ok(group.tooltip.includes(second.result));
    assert.ok(group.details.includes(first.result));
    const row = { name: 'Next', method: 'Ops::Next(Int32)Int32', file: 'Ops.cs', line: 5, width: 64,
        ok: true, proved: false, result: 'proved', opaqueAssumptions: [hash] };
    const methods = [];
    parseReport('PROVE_EDITOR ' + JSON.stringify(row), '/app/Demo.csproj', [], 'key', methods);
    assert.equal(methodGroups(source, false, methods)[0].title, 'Conditional · assumes hash');
});

test('a proof without debug symbols still counts and does not create a lens', () => {
    const proofs = [], methods = [];
    const line = 'PROVE_EDITOR ' + JSON.stringify({ ok: true, proved: true, name: 'Next', method: 'Ops::Next', result: 'proved' });
    parseReport(line, '/app/Demo.csproj', proofs, 'key', methods);
    assert.equal(proofs.length, 1);
    assert.equal(methods.length, 0);
});

test('CodeLens reads only current results, clicks show method details and a stale click does nothing', () => {
    const doc = { uri: { fsPath: '/Ops.cs' }, isDirty: false, version: 1, getText: () => source };
    let provider, show, output, enabled = true;
    const disposable = { dispose() {} };
    const vscode = {
        EventEmitter: class { fire() {} dispose() {} },
        Range: class {}, CodeLens: class { constructor(range, command) { this.command = command; } },
        workspace: { getConfiguration: () => ({ get: () => enabled }), textDocuments: [doc], asRelativePath: x => x },
        window: { createOutputChannel: () => ({ ...disposable, replace: s => { output = s; }, show() {} }) },
        languages: { registerCodeLensProvider(selector, p) { provider = p; return disposable; } },
        commands: { registerCommand(id, f) { show = f; return disposable; } }
    };
    const result = { versions: new Map(), methods: [{ ...method('proved', true), file: doc.uri.fsPath }] };
    const lenses = proofLenses(vscode, new Map([['/App.csproj', result]]));
    const [lens] = provider.provideCodeLenses(doc);
    show(...lens.command.arguments);
    assert.match(output, /Ops::Next.*\n.*App.csproj.*\nproved/);
    output = undefined;
    doc.version++;
    doc.isDirty = true;
    assert.deepEqual(provider.provideCodeLenses(doc), []);
    show(...lens.command.arguments);
    assert.equal(output, undefined);
    result.versions.set(doc.uri.fsPath, doc.version);
    lenses.update();
    assert.equal(provider.provideCodeLenses(doc).length, 1);
    enabled = false;
    assert.deepEqual(provider.provideCodeLenses(doc), []);
    lenses.dispose();
});

test('explanations use current source and stay with their own target and counterexample', () => {
    const input = 'n = 1 (0x1)';
    const proof = method('breaks its Ensures (IL_1) at Ops::Next when ' + input);
    const methods = [];
    parseReport('PROVE_EDITOR ' + JSON.stringify({
        ...proof.proof, name: proof.name, file: 'Ops.cs', line: 5, result: proof.result, ms: 6,
        explanations: [{ input, steps: [
            { kind: 'Requires', line: 5, detail: 'assumed' },
            { kind: 'Return', line: 6, detail: 'result = 1' },
            { kind: 'Ensures', line: 80, detail: 'false' }
        ] }]
    }), '/app/Demo.csproj', [], 'key', methods, 'net10.0');
    assert.equal(methods[0].proof.explanations, undefined);
    const [group] = methodGroups(source.replace('n >= 0', 'n > 0'), false,
        [...methods, method('proved', true, 'Zero wasm')]);
    assert.match(group.tooltip, /Explain failure/);
    assert.doesNotMatch(group.tooltip, /symbolic path/);
    assert.match(group.details, /Requires +L5 +n > 0 +✓ assumed/);
    assert.match(group.details, /Return +L6 +result = 1/);
    assert.match(group.details, /Ensures +L80 +✗ false/);
    assert.equal(group.details.split('Counterexample').length, 2);
    assert.ok(group.details.indexOf('Counterexample') < group.details.indexOf('Zero wasm'));
});

test('C# arena proofs find the declaration above a leading unsafe block', () => {
    const text = `[NoEscape]
static int Next(Arena arena) {
    unsafe {
        using var scope = arena.OpenObjectScope();
        return 0;
    }
}`;
    const [group] = methodGroups(text, false, [{ ...method('proved', true), line: 3 }]);
    assert.equal(group.line, 1);
});

test('suggestions accompany the original counterexample in the proof lens', () => {
    const row = method('overflows at Ops::Next when n = 2147483647');
    row.suggestions = ['Contract.Requires(n < int.MaxValue);', 'Contract.Ensures(Contract.Result<int>() == n + 1);'];
    const [group] = methodGroups(source, false, [row]);
    assert.match(group.title, /Failed.*Suggested contracts/);
    for (const text of [group.details, group.tooltip]) {
        assert.ok(text.includes(row.result));
        assert.ok(text.includes(row.suggestions.join('\n')));
    }
});

test('approved dependencies remain visible in details and an unrelated assumption still wins', () => {
    const accepted = method('proved (accepted by policy: the trusted receiver contract for IConfig::get_Item)', true);
    accepted.proof.proved = true;
    const [group] = methodGroups(source, false, [accepted]);
    assert.match(group.title, /✓ Proven/);
    assert.match(group.tooltip, /accepted by policy: .*IConfig::get_Item/);
    const mixed = method('proved (conditional on an Assume) (accepted by policy: IConfig::get_Item)', true);
    assert.equal(methodGroups(source, false, [accepted, mixed])[0].title, 'Conditional · 2 checks');
});
