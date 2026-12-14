'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const { locate, indexContracts, contractHovers } = require('../contracts');

test('narrow a call within one sequence point or decline ambiguous ranges', () => {
    const cs = { file: 'test.cs', line: 3, column: 5 };
    assert.deepEqual(locate('return Counter.Next(-1);', cs, 'Next', true),
        { method: { line: 2, column: 19, length: 4 }, argument: { line: 2, column: 24, length: 2 } });
    assert.equal(locate('Next(3) + Next(4)', cs, 'Next', true), undefined);
    assert.equal(locate('NotNext(4)', cs, 'Next', true), undefined);
    assert.equal(locate('Next(x + y)', cs, 'Next', true).argument, undefined);
    assert.equal(locate('Next(x)', cs, 'Next', false).argument, undefined);
    const fs = { ...cs, file: 'test.fs' };
    assert.deepEqual(locate('SomeModule.\n  next x', fs, 'next', true),
        { method: { line: 3, column: 2, length: 4 }, argument: { line: 3, column: 7, length: 1 } });
});

test('source must be a compile input and a violation must belong to the correct run and clause', async () => {
    const source = new Map([['Ops.cs', 'Contract.Requires(\n    n >= 0);'], ['Caller.cs', 'Ops.Next(-1)']]);
    const proof = { width: 64, run: 'first', method: 'Ops::Next(Int32)Int32', assembly: 'Ops', ok: true };
    const call = { caller: 3, pc: 20 };
    const binding = {
        proof, parameters: ['n'], name: 'Next', result: 'proved', target: 'net10.0',
        conditions: [{ kind: 'Requires', pc: 7, at: { file: 'Ops.cs', line: 1, column: 1, endLine: 2, endColumn: 13 } }],
        locations: [{ ...call, at: { file: 'Caller.cs', line: 1, column: 1, endLine: 1, endColumn: 13 } }]
    };
    const issue = { proof, file: 'Caller.cs', code: 'PROVE001', message: 'Caller (nint 64): breaks the Requires of Ops::Next at C::Run',
        requirement: { ...call, clause: 7, method: proof.method, assembly: proof.assembly } };
    const issues = [issue, { ...issue, proof: { ...proof, run: 'second' } },
        { ...issue, requirement: { ...issue.requirement, clause: 4 } }, { ...issue, warning: true }];
    const result = { bindings: [binding], inputs: new Set(['Caller.cs']), issues };
    const index = () => indexContracts(result, source, new AbortController().signal);
    assert.equal((await index()).size, 0);
    result.inputs.add('Ops.cs');
    const calls = await index();
    assert.equal(calls.get('Caller.cs').get(0)[0].callee.status, '✓ Proven');
    assert.equal(issue.violation.message, 'Call to Ops.Next violates Contract.Requires(n >= 0)');
    assert.ok(issues.slice(1).every(i => !i.violation));
});

test('hover uses only cached current results and treats source as plain text', () => {
    const doc = { uri: { fsPath: 'Call.fs' }, isDirty: false, version: 1 };
    let provider, enabled = true;
    const vscode = {
        languages: { registerHoverProvider(selector, p) { provider = p; } },
        workspace: { textDocuments: [doc], getConfiguration: () => ({ get: () => enabled }), asRelativePath: x => x },
        Hover: class { constructor(blocks) { this.blocks = blocks; } }, Range: class {},
        MarkdownString: class {
            text = []; appendText(v) { this.text.push(v); return this; }
            appendMarkdown(s) { assert.doesNotMatch(s, /command:/); return this; }
        }
    };
    const callee = { status: 'Skipped', signature: 'A.next(n: Int32) → Int32', width: 32, target: 'Zero wasm',
        clauses: [{ file: 'A.fs', kind: 'Requires', expression: '[link](command:test)' }] };
    const sites = [{ column: 5, length: 4, callee, warnings: [] }];
    const result = { versions: new Map(), calls: new Map([['Call.fs', new Map([[1, sites]])]]) };
    contractHovers(vscode, new Map([['P.fsproj', result]]));
    const hover = (character = 6) => provider.provideHover(doc, { line: 1, character }, {});
    assert.match(hover().blocks[0].text.join(' '), /Skipped.*Zero wasm.*command:test/);
    assert.equal(hover(9), undefined);
    enabled = false;
    assert.equal(hover(), undefined);
    enabled = true;
    doc.isDirty = true;
    assert.equal(hover(), undefined);
    result.versions.set('Call.fs', 1);
    assert.ok(hover());
    vscode.workspace.textDocuments.push({ uri: { fsPath: 'A.fs' }, isDirty: true, version: 5 });
    assert.equal(hover(), undefined);
});
