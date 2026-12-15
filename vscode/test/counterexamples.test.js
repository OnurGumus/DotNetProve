'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { explain } = require('../counterexamples');
const { testCall, unquoteActions } = require('../unquote');

const args = [
    { name: 'limit', type: 'Int32', value: '1' },
    { name: 'fee', type: 'Int32', value: '2' }
];

test('a multiline expression uses the exact span and the selected model once', () => {
    const lines = ['let after = charge limit fee', 'else after =', '    int64 limit'];
    const at = { line: 2, column: 6, endLine: 3, endColumn: lines[2].length + 1 };
    const text = explain({ arguments: args, steps: [
        { kind: 'Local', detail: 'after = 3', binding: { name: 'after', value: '3' }, line: 1, column: 1, endLine: 1, endColumn: lines[0].length + 1 },
        { ...at, kind: 'Compare', detail: '3 == 1 → false' },
        { ...at, kind: 'Return', detail: 'result = false' }
    ] }, lines, true);
    assert.match(text, /charge limit fee\n +Values +charge 1 2/);
    assert.match(text, /after = int64 limit\n +Values +3 = int64 1\n +Compare +L2 +3 = 1 → false/);
    assert.doesNotMatch(text, /else/);
    assert.equal(text.match(/Expression/g).length, 2);
});

test('unavailable spans, string contents and code with side effects are never substituted', () => {
    for (const source of ['return log("limit");', 'return limit++;', 'return limit /* fee */;', 'return x => limit;']) {
        const text = explain({ arguments: args, steps: [
            { kind: 'Evaluate', line: 1, column: 1, endLine: 1, endColumn: source.length + 1, detail: '1 + 1 = 2' },
            { kind: 'Compare', line: 1, column: 1, endLine: 2, endColumn: 40, detail: '2 == 1 → false' }
        ] }, [source], false);
        assert.doesNotMatch(text, /Values/);
        assert.match(text, /2 == 1 → false/);
    }
});

const header = 'let fits (limit: int) (fee: int) =';
const example = { testableSpec: true, arguments: args };
const method = {
    file: '/Demo.fs', line: 3, target: 'net10.0', name: 'fits', result: 'returns false at Demo::fits',
    proof: { run: 'run', method: 'Demo::fits(Int32,Int32)Boolean', ok: false }, explanations: [example]
};

test('Unquote calls preserve F# argument grouping, signed literals and 64-bit precision', () => {
    const row = { ...method, target: 'Zero dotnet',
        proof: { ...method.proof, method: 'Store.Demo::fits(Int64,UInt64,UInt32,Boolean)Boolean' } };
    const e = { testableSpec: true, arguments: [
        { type: 'Int64', name: 'x', value: '-9223372036854775808' },
        { type: 'UInt64', name: 'y', value: '18446744073709551615' },
        { type: 'UInt32', name: 'z', value: '0' },
        { type: 'Boolean', name: 'ok', value: 'true' }
    ] };
    assert.equal(testCall('let fits (x, y, z, ok) =', row, e),
        'global.Store.Demo.fits ((-9223372036854775808L), 18446744073709551615UL, 0u, true)');
    assert.equal(testCall(header, method, example), 'global.Demo.fits 1 2');
});

test('unsupported signatures, native targets, partial and untrusted data cannot produce tests', () => {
    for (const change of [
        { target: 'Zero c64' }, { target: 'Zero linux-x64, linux-arm64' },
        { result: 'skipped: unsupported' }, { result: 'returns false: z3 says unknown' },
        { proof: { ...method.proof, ok: true } },
        { proof: { ok: false, method: 'Other()::fits(Int32,Int32)Boolean' } }
    ]) assert.equal(testCall(header, { ...method, ...change }, example), undefined);
    for (const change of [{ testableSpec: false }, { arguments: args.slice(1) },
        { arguments: [...args].reverse() }, { arguments: null },
        ...['1; run()', '2147483648', '1.2', '0x2'].map(value => ({ arguments: [args[0], { ...args[1], value }] }))
    ]) assert.equal(testCall(header, method, { ...example, ...change }), undefined);
    assert.equal(testCall('let fits (limit, fee) extra =', method, example), undefined);
});

test('F# quick fix opens an untitled test and ignores stale versions or replaced proofs', async () => {
    const doc = { uri: { scheme: 'file', fsPath: method.file }, version: 5, isDirty: true,
        getText: () => 'module Demo\n[<Prove>]\n' + header + '\n    fee <= limit' };
    const results = new Map([['Demo.fsproj', { versions: new Map([[method.file, 5]]), methods: [method] }]]);
    let provider, show, draft;
    unquoteActions({
        CodeActionKind: { QuickFix: 'quickfix' }, CodeAction: class {},
        workspace: { textDocuments: [doc], openTextDocument: options => options },
        window: { showTextDocument: value => { draft = value; } },
        commands: { registerCommand: (_, fn) => { show = fn; } },
        languages: { registerCodeActionsProvider: (_, p) => { provider = p; } }
    }, results);
    const actions = line => provider.provideCodeActions(doc, { start: { line } }, {}, {});
    assert.equal(actions(0).length, 0);
    assert.equal(actions(3).length, 1);
    const [action] = actions(2);
    await show(...action.command.arguments);
    assert.equal(draft.language, 'fsharp');
    assert.match(draft.content, /\[<Xunit.Fact>\][\s\S]+test <@ global.Demo.fits 1 2 @>/);
    draft = undefined;
    doc.version++;
    assert.equal(actions(2).length, 0);
    await show(...action.command.arguments);
    assert.equal(draft, undefined);
    doc.version--;
    results.clear();
    await show(...action.command.arguments);
    assert.equal(draft, undefined);
});

test('a hidden F# binding or C# write cannot reuse an obsolete argument value', () => {
    for (const [fsharp, first, last] of [
        [true, 'let limit = limit + 2', 'limit > fee'],
        [false, 'limit += 2;', 'return limit > fee;']
    ]) {
        const text = explain({ arguments: args, steps: [
            { kind: 'Compare', detail: '3 > 2', line: 2, column: 1, endLine: 2, endColumn: last.length + 1 }
        ] }, [first, last], fsharp);
        assert.match(text, /Values +limit > 2/);
        assert.doesNotMatch(text, /Values +1 > 2/);
    }
});
