'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { scopes, combine, contractActions } = require('../contractActions');
const { scopedEntries } = require('../discovery');

test('C# scopes use balanced bodies and distinguish overloads even with braces in comments and literals', () => {
    const text = [
        'class C {', '  int Read(long x) => 0;', '  int Read(int x)', '  {', '    // }',
        '    if (x > 0) { Print("}"); }', '    return x;', '  }', '}', ''
    ].join('\r\n');
    for (const line of [2, 4, 6, 7]) assert.deepEqual(scopes(text, 'c.cs', line)[0],
        { name: 'Read', kind: 'method', start: 2, end: 7 });
    assert.equal(scopes(text, 'c.cs', 1)[0].start, 1);
    assert.equal(scopes(text, 'c.cs', 8)[0].kind, 'file');
});

test('F# local bindings, sibling modules, file modules and members use their enclosing scopes', () => {
    const text = [
        'module Top', 'module A =', '    let read x =', '        let y = x + 1', '        y',
        'module B =', '    type C() =', '        member _.Read(x: int) = x', 'let twice x = 2*x'
    ].join('\n');
    for (const i of [2, 3, 4]) assert.deepEqual(scopes(text, 'A.fs', i).map(s => [s.name, s.end]),
        [['read', 4], ['A', 4], [undefined, 8]]);
    assert.deepEqual(scopes(text, 'A.fs', 7).map(s => s.name), ['Read', 'B', undefined]);
    assert.deepEqual(scopes(text, 'A.fs', 8).map(s => s.name), ['twice', 'Top', undefined]);
    assert.deepEqual(scopes(text, 'A.fs', 5).map(s => s.name), ['B', undefined]);
});

test('picker keeps guards opt-in with dependent promises and combines independent expression edits once', () => {
    const source = 'module A\r\nlet f (x: int) = max 0 (min x 100)\r\nlet g (x: int) = 10 / x';
    const item = { file: 'A.fs', name: 'f', line: 1, choices: [['[<Pure>]'], ['[<NoAlloc>]'],
        ['Contract.Ensures(Contract.Result<int>() >= 0)', 'Contract.Ensures(Contract.Result<int>() <= 100)']] };
    const other = { ...item, name: 'g', line: 2, choices: [['Contract.Requires(x <> 0)', 'Contract.Ensures(Contract.Result<int>() = 10 / x)']] };
    const entries = scopedEntries(source, [other, item]);
    assert.deepEqual(entries.map(e => e.picked), [true, false, true, true, false]);
    assert.equal(entries[4].choice.length, 2);
    const preview = combine(source, entries.filter(e => e.picked));
    assert.equal(preview.changes.length, 1);
    assert.equal(preview.text, ['module A', '[<global.System.Diagnostics.Contracts.Pure>]', 'let f (x: int) =',
        '    global.System.Diagnostics.Contracts.Contract.Ensures(global.System.Diagnostics.Contracts.Contract.Result<int>() >= 0)',
        '    global.System.Diagnostics.Contracts.Contract.Ensures(global.System.Diagnostics.Contracts.Contract.Result<int>() <= 100)',
        '    max 0 (min x 100)', 'let g (x: int) = 10 / x'].join('\r\n'));
    assert.deepEqual(scopedEntries(source, [{ ...item, manual: true }]), []);
    assert.deepEqual(scopedEntries(source, [{ ...item, choices: [], advice: [{ level: 'Suggested', text: 'hint' }] }]), []);
});

test('opening the menu never launches a build and stale commands do nothing', () => {
    const doc = { uri: { scheme: 'file', fsPath: 'A.fs' }, version: 1, getText: () => 'module A\nlet f x = x' };
    const [provider, run] = contractActions({
        CodeActionKind: { RefactorRewrite: 'refactor.rewrite', QuickFix: 'quickfix' }, CodeAction: class {},
        languages: { registerCodeActionsProvider: (_, p) => p },
        commands: { registerCommand: (_, c) => c }, workspace: { textDocuments: [doc] }
    }, () => true, scope => scope.name);
    const range = { start: { line: 1 } };
    assert.deepEqual(provider.provideCodeActions(doc, range, {}, { isCancellationRequested: true }), []);
    const actions = provider.provideCodeActions(doc, range, {}, {});
    assert.equal(actions.length, 3);
    const only = { contains: k => k === 'quickfix' };
    assert.equal(provider.provideCodeActions(doc, range, { only }, {}).length, 3);
    assert.equal(run(...actions[0].command.arguments), 'f');
    doc.version++;
    assert.equal(run(...actions[0].command.arguments), undefined);
});

test('combined edits preserve shifted diagnostics and require the same proved targets for every method', () => {
    const { verifiedSelection } = require('../discovery');
    const methods = ['First', 'Last'].map(method => ({ file: 'x.cs', method, assembly: 'Tests', runs: ['net10'] }));
    const caller = { assembly: 'Tests', run: 'net10', method: 'Caller' };
    const issue = { proof: caller, file: 'x.cs', code: 'PROVE001', line: 15, column: 9, message: 'failure' };
    const before = { runCount: 1, proofs: [caller], issues: [issue] };
    const edits = [1, 14].map(line => ({ line, column: 0, insert: '    [Pure]\n' }));
    const after = { runCount: 1, proofs: [caller, ...methods.map(m => ({ ...m, run: 'net10', proved: true }))],
        issues: [{ ...issue, line: 17 }] };
    assert.equal(verifiedSelection(before, after, methods, edits), true);
    after.issues[0].line--;
    assert.equal(verifiedSelection(before, after, methods, edits), false);
    after.issues = [];
    after.proofs[2].run = 'net11';
    assert.equal(verifiedSelection(before, after, methods, edits), false);
    after.proofs.pop();
    assert.equal(verifiedSelection(before, after, methods, edits), false);
});

test('a completed C# local function does not hide the method at its first sequence point', () => {
    for (const local of [['int Local(int y) => y;'], ['int Local(int y)', '{', '    return y;', '}']]) {
        const lines = ['class C {', '    int Outer(int x)', '    {', ...local.map(s => '        ' + s),
            '        return Local(x);', '    }', '    int Next(int x) => x;', '}'];
        const source = lines.join('\n');
        const line = 3 + local.length;
        assert.deepEqual(scopes(source, 'C.cs', line)[0], { kind: 'method', name: 'Outer', start: 1, end: line + 1 });
        const clause = 'Contract.Ensures(Contract.Result<int>() == x);';
        const entries = scopedEntries(source, [{ file: 'C.cs', name: 'Outer', line, choices: [[clause]] }]);
        assert.equal(entries.length, 1);
        assert.equal(combine(source, entries).text.split('\n')[3].trim(),
            'global::System.Diagnostics.Contracts.Contract.Ensures(global::System.Diagnostics.Contracts.Contract.Result<int>() == x);');
        assert.equal(scopes(source, 'C.cs', line + 2)[0].name, 'Next');
    }
});
