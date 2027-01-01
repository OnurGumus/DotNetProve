'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { explain } = require('../counterexamples');
const { testCall, unquoteActions, sourceModule } = require('../unquote');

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
    assert.equal(testCall('let fits (x, y, z, ok) =', row, e, 'Store.Demo'),
        'global.Store.Demo.fits ((-9223372036854775808L), 18446744073709551615UL, 0u, true)');
    assert.equal(testCall(header, method, example, 'Demo'), 'global.Demo.fits 1 2');
});

test('unsupported signatures, native targets, partial and untrusted data cannot produce tests', () => {
    for (const change of [
        { target: 'Zero c64' }, { target: 'Zero linux-x64, linux-arm64' },
        { result: 'skipped: unsupported' }, { result: 'returns false: z3 says unknown' },
        { proof: { ...method.proof, ok: true } },
        { proof: { ok: false, method: 'Other()::fits(Int32,Int32)Boolean' } }
    ]) assert.equal(testCall(header, { ...method, ...change }, example, 'Demo'), undefined);
    for (const change of [{ testableSpec: false }, { arguments: args.slice(1) },
        { arguments: [...args].reverse() }, { arguments: null },
        ...['1; run()', '2147483648', '1.2', '0x2'].map(value => ({ arguments: [args[0], { ...args[1], value }] }))
    ]) assert.equal(testCall(header, method, { ...example, ...change }, 'Demo'), undefined);
    assert.equal(testCall('let fits (limit, fee) extra =', method, example, 'Demo'), undefined);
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

test('optimized F# patterns cannot substitute an argument through a shadowing binding', () => {
    for (const binding of ['let (limit, _) = (limit + 2, 0)', 'let limit, _ = (limit + 2, 0)',
        'match limit + 2 with | limit ->', 'let (|Identity|) x = x']) {
        const lines = [header, binding, 'limit < fee'];
        const text = explain({ arguments: args, steps: [
            { kind: 'Compare', detail: '3 < 2 → false', line: 3, column: 1, endLine: 3, endColumn: 12 }
        ] }, lines, true, lines, 0, 'fits');
        assert.match(text, /Expression +L3 +limit < fee\n +Compare +L3 +3 < 2 → false/);
        assert.doesNotMatch(text, /Values/);
    }
});

test('Unquote requires the compiled owner to match the declared F# module', () => {
    const code = ['[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]', 'module Demo', header];
    const suffixed = { ...method, proof: { ...method.proof, method: 'DemoModule::fits(Int32,Int32)Boolean' } };
    assert.equal(testCall(header, suffixed, example, sourceModule(code, 2)), undefined);
    assert.equal(testCall(header, method, example, sourceModule([header], 0)), undefined);
    assert.equal(sourceModule(['namespace Store', 'module Demo =', header], 2), 'Store.Demo');
    assert.equal(sourceModule(['module Store.Demo', header], 1), 'Store.Demo');
    const siblings = ['namespace Store', 'module First =', 'let x = 1', 'module Demo =', header];
    const scoped = { ...method, proof: { ...method.proof, method: 'Store.Demo::fits(Int32,Int32)Boolean' } };
    assert.equal(testCall(header, scoped, example, sourceModule(siblings, 4)), 'global.Store.Demo.fits 1 2');
    assert.equal(testCall(header, method, example, sourceModule(siblings, 4)), undefined);
});

test('C# aliases, multiline writes and deconstruction never reuse stale inputs', () => {
    for (const write of ['Change(ref\nlimit);', 'Set(out\nlimit);', 'var ptr = &limit; *ptr = 2;', 'limit\n= 2;',
        '(limit, fee)\n= (fee, limit + 1);', '++\nlimit;', 'limit\n<<= 1;']) {
        const lines = [...write.split('\n'), 'return limit < fee;'];
        const text = explain({ arguments: args, steps: [
            { kind: 'Compare', detail: '2 < 2 → false', line: lines.length, column: 1,
                endLine: lines.length, endColumn: lines.at(-1).length + 1 }
        ] }, lines, false);
        assert.match(text, /Expression +L\d +limit < fee/);
        assert.doesNotMatch(text, /Values +1 </);
        assert.match(text, /Compare +L\d +2 < 2 → false/);
    }
});

test('Unquote renders a direct record and parenthesizes a union argument', () => {
    const row = { name: 'add', target: 'net10.0', result: 'returns false',
        proof: { ok: false, method: 'Payroll::add(Payroll/Person,Payroll/Income)Boolean' } };
    const person = { kind: 'record', value: 'Payroll/Person', fields: ['Incomes'],
        items: [{ kind: 'list', value: 'Payroll/Income', items: [] }] };
    const income = { kind: 'case', value: 'Payroll/Income/Freelancer', items: [{ kind: 'Decimal', value: '1' }] };
    const call = () => testCall('let add (p: Person) (i: Income) =', row, { testableSpec: true, arguments: [
        { name: 'p', type: 'Payroll/Person', tree: person }, { name: 'i', type: 'Payroll/Income', tree: income }
    ] }, 'Payroll');
    assert.equal(call(), 'global.Payroll.add ({ ``Incomes`` = [] } : global.``Payroll``.``Person``) (global.``Payroll``.``Income``.``Freelancer`` 1m)');
    income.value = 'Payroll/Other/Freelancer';
    assert.equal(call(), undefined);
});

test('Unquote escapes F# keywords in qualified names and record fields', () => {
    const type = 'Payroll.match/type';
    const row = { name: 'valid', target: 'net10.0', result: 'returns false',
        proof: { ok: false, method: 'Payroll::valid(' + type + ')Boolean' } };
    const tree = { kind: 'record', value: type, fields: ['let'], items: [{ kind: 'Boolean', value: 'true' }] };
    const call = testCall('let valid p =', row, { testableSpec: true, arguments: [{ name: 'p', type, tree }] }, 'Payroll');
    assert.equal(call, 'global.Payroll.valid ({ ``let`` = true } : global.``Payroll``.``match``.``type``)');
});

test('Unquote preserves nulls and UTF-16 code units in F# string lists', () => {
    const type = 'Microsoft.FSharp.Collections.FSharpList`1<String>';
    const row = { name: 'valid', target: 'net10.0', result: 'returns false',
        proof: { ok: false, method: 'Names::valid(' + type + ')Boolean' } };
    const lone = { kind: 'String', value: '\ufffd', utf16: [0xd800] };
    const tree = { kind: 'list', value: 'String', items: [
        { kind: 'null', value: 'null' }, { kind: 'String', value: '\ud83d\ude00' }, lone
    ] };
    const call = () => testCall('let valid (xs: string list) =', row, { testableSpec: true,
        arguments: [{ name: 'xs', type, tree }] }, 'Names');
    assert.equal(call(), "global.Names.valid [null; \"\\ud83d\\ude00\"; global.System.String([| '\\ud800' |])]");
    for (const invalid of [null, [], [65536], [-1], [1.5], ['1; run()'], [0, 1]]) {
        lone.utf16 = invalid;
        assert.equal(call(), undefined);
    }
});

test('Unquote builds nested F# lists from typed data and ignores display text', () => {
    const type = 'Microsoft.FSharp.Collections.FSharpList`1<Payroll/Person>';
    const row = { name: 'eligible', target: 'net10.0', result: 'returns false',
        proof: { ok: false, method: 'Payroll::eligible(' + type + ')Boolean' } };
    const income = { kind: 'case', value: 'Payroll/Income/Salary', items: [{ kind: 'Decimal', value: '-7000.01' }] };
    const person = { kind: 'record', value: 'Payroll/Person', fields: ['Name', 'Incomes'], items: [
        { kind: 'String', value: 'A"\\\n' }, { kind: 'list', value: 'Payroll/Income', items: [income] }
    ] };
    const tree = { kind: 'list', value: 'Payroll/Person', items: [person] };
    const call = () => testCall('let eligible (people: Person list) =', row, { testableSpec: true,
        arguments: [{ name: 'people', type, value: 'ignored()', tree }] }, 'Payroll');
    assert.equal(call(), 'global.Payroll.eligible [({ ``Name`` = "A\\u0022\\u005c\\u000a"; ``Incomes`` = [global.``Payroll``.``Income``.``Salary`` (-7000.01m)] } : global.``Payroll``.``Person``)]');
    income.items[0].value = '79228162514264337593543950336';
    assert.equal(call(), undefined);
    income.items[0].value = '1; run()';
    assert.equal(call(), undefined);
    income.items[0].value = '1';
    person.fields[1] = 'Incomes; run()';
    assert.equal(call(), undefined);
    person.fields.pop();
    assert.equal(call(), undefined);
    tree.items = [];
    assert.equal(call(), 'global.Payroll.eligible []');
    delete tree.items;
    assert.equal(call(), undefined);
});
