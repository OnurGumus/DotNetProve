'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { proposals, proposalEdit, verifiedProposal } = require('../discovery');

const method = { assembly: 'Demo', method: 'Example::At(Int32[],Int32)Int32', name: 'At',
    file: 'Demo.cs', line: 1, callers: 0, run: 'a', suggestions: ['[Pure]', '[NoAlloc]', 'Contract.Requires(i >= 0);'] };

test('only common edits are offered on all targets and guards stay with their promises', () => {
    const result = { runCount: 2, discoveries: [method] };
    assert.deepEqual(proposals(result), []);
    result.discoveries.push({ ...method, run: 'b', suggestions: ['[Pure]', 'Contract.Requires(i >= 1);'] });
    assert.deepEqual(proposals(result)[0].choices, [['[Pure]']]);
    result.discoveries[1].run = 'a';
    assert.deepEqual(proposals(result), []);
});

test('attributes use the source language, preserve CRLF, and never guess a mismatched declaration', () => {
    const cs = 'class Example {\r\n    public int At(int[] a, int i) => a[i];\r\n}';
    const fs = 'module Example\nlet at (a: int[]) (i: int) = a[i]';
    assert.equal(proposalEdit(cs, method, ['[Pure]']).text,
        cs.replace('    public', '    [global::System.Diagnostics.Contracts.Pure]\r\n    public'));
    assert.equal(proposalEdit(fs, { ...method, file: 'Demo.fs', name: 'at' }, ['[<NoEscape>]']).text,
        fs.replace('let at', '[<NoEscape>]\nlet at'));
    assert.equal(proposalEdit(cs.replace('At(', 'Other('), method, ['[NoAlloc]']), undefined);
});

test('applying a suggestion requires an actual proof on each target and preserves previous checks', () => {
    const old = { ...method, method: 'caller', ok: true, proved: true };
    const before = { runCount: 2, proofs: [old], issues: [] };
    const after = { runCount: 2, proofs: [old, { ...method, proved: true }], issues: [] };
    assert.equal(verifiedProposal(before, after, method), false);
    after.proofs.push({ ...method, run: 'b', proved: true });
    assert.equal(verifiedProposal(before, after, method), true);
    after.proofs[0] = { ...old, ok: false, proved: false };
    assert.equal(verifiedProposal(before, after, method), false);
});

test('advice stays copy-only and carries counterexamples and gaps separately from proved contracts', () => {
    const { reviewEntries } = require('../discovery');
    const advice = [
        { level: 'Suggested', text: 'Contract.Requires(i >= 0);' },
        { level: 'Required for proof', text: 'Review the loop.' },
        { level: 'Incomplete', text: 'Budget exhausted.' }
    ];
    const row = { ...method, suggestions: [], advice };
    const [item] = proposals({ runCount: 1, discoveries: [row] });
    assert.deepEqual(item.choices, []);
    const [entry] = reviewEntries(item);
    assert.equal(entry.readOnly, true);
    assert.match(entry.detail, /unverified.*\nRequired for proof.*\nIncomplete/);
    assert.deepEqual(entry.choice, [advice[0].text]);
    assert.equal(proposalEdit('class C {\n    public int At(int i) => i;\n}', item, entry.choice), undefined);
    const other = { ...row, run: 'b', advice: [{ level: 'Refuted', text: 'Caller failed' }] };
    assert.deepEqual(proposals({ runCount: 2, discoveries: [row, other] }), []);
    const [refuted] = proposals({ runCount: 1, discoveries: [other] });
    assert.equal(reviewEntries(refuted)[0].readOnly, true);
    assert.match(reviewEntries(refuted)[0].choice[0], /Refuted/);
});

test('conditional attributes in another build preclude automatic duplicate insertion', () => {
    const text = 'class Demo {\n#if SELF_PROOF\n    [Pure]\n#endif\n    public int At(int i) => i;\n}';
    assert.equal(proposalEdit(text, { ...method, line: 4 }, ['[Pure]']), undefined);
});

test('a preview preserves existing caller diagnostics at their translated locations', () => {
    const proof = { ...method, method: 'caller', ok: false, proved: false };
    const issue = { proof, file: method.file, line: 5, column: 2, message: 'invalid input' };
    const before = { runCount: 1, proofs: [proof], issues: [issue] };
    const shifted = { ...issue, line: 6 };
    const after = { runCount: 1, proofs: [proof, { ...method, proved: true }], issues: [shifted] };
    const edit = { line: 1, column: 0, endColumn: 0, insert: '[Pure]\n' };
    assert.equal(verifiedProposal(before, after, method, edit), true);
    after.issues.push(shifted);
    assert.equal(verifiedProposal(before, after, method, edit), false);
    after.issues = [issue];
    assert.equal(verifiedProposal(before, after, method, edit), false);
});
