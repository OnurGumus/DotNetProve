'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const { overflowEdit, verified } = require('../quickFix');

const proof = { run: 'first', assembly: 'A', method: 'Counter::prev(Int32)Int32', width: 64, proved: false, ok: false };
const issue = { file: 'Counter.fs', line: 2, code: 'PROVE001', proof,
    message: 'prev (nint 64): breaks its Ensures (IL_1) at Counter::prev when n = -2147483648 (0x80000000)' };
const text = 'let prev (n: int) =\r\n    Contract.Requires(n <= 0) // sign\r\n    Contract.Ensures(Contract.Result<int>() < n)\r\n    n - 1';

test('Quick Fix keeps CRLF and comments and only proposes a matching Int32 endpoint', () => {
    const edit = overflowEdit(text, issue);
    assert.equal(edit.text, text.replace('n <= 0', 'n <= 0 && n > System.Int32.MinValue'));
    for (const other of [text.replace('n <=', 'x <='), text.replace('n <= 0', 'n = 0'),
        text.replace('n <= 0', 'n <= 0 || n > 2'), text.replace('n: int', 'n: int64'),
        text.replace('prev', 'other'), text.replace(' < n', ' > n')]) assert.equal(overflowEdit(other, issue), undefined);
    assert.equal(overflowEdit(text, { ...issue, message: issue.message.replace('-2147483648', '0') }), undefined);
    assert.equal(overflowEdit(text, { ...issue, warning: true }), undefined);
});

test('empty, missing, wrong, bounded or skipped target proofs cannot justify an edit', () => {
    const next = { ...proof, proved: true, ok: true };
    const baseline = { proofs: [proof], issues: [issue] };
    for (const proofs of [[], [proof], [{ ...next, run: 'other' }], [{ ...next, proved: false }],
        [{ ...next, width: 32 }], [{ ...next, method: 'another' }], [next, next]]) {
        assert.equal(verified(baseline, { proofs, issues: [] }, issue), false);
    }
    assert.equal(verified(baseline, { proofs: [next], issues: [] }, issue), true);
});

test('C# Quick Fix skips diagnostic comments, block comments and blank lines while preserving the exact source', () => {
    const source = [
        'public static int Next(int n)', '{', '    // Inputs', '    Contract.Requires(n >= 0);',
        '    // Next (nint 64): breaks its Ensures (IL_0014) when n = 2147483647',
        '    /* Contract.Requires(n == 42);', '    */', '',
        '    Contract.Ensures(Contract.Result<int>() > n);', '    return n + 1;', '}'
    ].join('\n').replace('0);\n', '0);\r\n');
    const failure = { ...issue, line: 8, file: 'Counter.cs', proof: { ...proof, method: 'Counter::Next(Int32)Int32' },
        message: 'Next (nint 64): breaks its Ensures (IL_0014) at Counter::Next when n = 2147483647 (0x7FFFFFFF)' };
    const edit = overflowEdit(source, failure);
    assert.equal(edit.line, 3);
    assert.equal(edit.text, source.replace('n >= 0', 'n >= 0 && n < int.MaxValue'));
    for (const code of ['#if DEBUG', 'Contract.Requires(n != 1);', 'n++;', 'Log("hello");']) {
        assert.equal(overflowEdit(source.replace('    // Next', '    ' + code + ' // Next'), failure), undefined);
        assert.equal(overflowEdit(source.replace('// Inputs', code), failure), undefined);
    }
});

test('F# Quick Fix skips comments and whitespace between the contracts', () => {
    const source = text.replace('    Contract.Ensures', '    (* note *)\r\n\r\n    // detail\r\n    Contract.Ensures');
    const edit = overflowEdit(source, { ...issue, line: 5 });
    assert.equal(edit.line, 1);
    assert.equal(edit.text, source.replace('n <= 0', 'n <= 0 && n > System.Int32.MinValue'));
});

test('inferred contracts preserve expression bodies, CRLF and clause order', () => {
    const { inferenceEdit } = require('../quickFix');
    const method = { name: 'Half', file: 'C.cs', line: 1, suggestions: ['Contract.Ensures(Contract.Result<int>() >= 0);'] };
    const source = 'using System.Diagnostics.Contracts;\r\n    static int Half(int n) => n / 2;\r\n';
    const edit = inferenceEdit(source, method);
    assert.equal(edit.text, source.replace(' => n / 2;', '\r\n    {\r\n        ' + method.suggestions[0] + '\r\n        return n / 2;\r\n    }'));
    const block = 'using System.Diagnostics.Contracts;\nstatic int Half(int n)\n{\n    Contract.Requires(n >= 0);\n    return n / 2;\n}';
    assert.equal(inferenceEdit(block, { ...method, line: 3 }).text,
        block.replace('    return', '    ' + method.suggestions[0] + '\n    return'));
    assert.equal(inferenceEdit(source.replace('Half', 'Other'), method), undefined);
    assert.equal(inferenceEdit(source.replace(';\r\n    static', ';\r\n// static'), method), undefined);
});

test('inference leaves standard argument guards at the start of the method', () => {
    const { inferenceEdit } = require('../quickFix');
    const source = ['using System.Diagnostics.Contracts;', 'static int Next(int n)', '{',
        '    ArgumentOutOfRangeException.ThrowIfNegative(n);', '    Contract.Requires(n != 42);',
        '    return checked(n + 1);', '}'].join('\n');
    const suggestions = ['Contract.Requires(n < int.MaxValue);', 'Contract.Ensures(Contract.Result<int>() == n + 1);'];
    const edit = inferenceEdit(source, { name: 'Next', file: 'C.cs', line: 3, suggestions });
    assert.equal(edit.text, source.replace('    return', '    ' + suggestions.join('\n    ') + '\n    return'));
});

test('verification remaps columns and rejects extra diagnostics or changed severity', () => {
    const other = { ...proof, method: 'Counter::other(Int32)Int32' };
    const old = { ...issue, proof: other, line: 1, column: 40, warning: true };
    const baseline = { proofs: [proof, other], issues: [issue, old] };
    const edit = overflowEdit(text, issue);
    const moved = { ...old, column: old.column + edit.insert.length };
    const check = issues => verified(baseline, { proofs: [{ ...proof, proved: true, ok: true }, other], issues }, issue, edit);
    assert.equal(check([moved]), true);
    assert.equal(check([old]), false);
    assert.equal(check([moved, moved]), false);
    assert.equal(check([{ ...moved, warning: false }]), false);
});
