'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { proofCounts, statusText, describeIssue, inlineLabels } = require('../presentation');
const { parseReport } = require('../check');
const issue = result => ({ code: 'PROVE001', message: 'next (nint 64): ' + result });

test('a method with two violations counts once, with separate diagnostics', () => {
    const output = [
        'ok   Valid (nint 64): proved [35 ms]',
        'FAIL Run (nint 64): returns false at D::Run when n = 0',
        '       divides by zero at D::Run when n = 1 [9 ms]',
        'D.cs(5,6): error PROVE001: Run (nint 64): returns false at D::Run when n = 0',
        'D.cs(5,6): error PROVE001: Run (nint 64): divides by zero at D::Run when n = 1',
        'FAIL Print (nint 64): skipped: unsupported call [0 ms]'
    ].join('\r\n');
    const counts = proofCounts(output);
    assert.deepEqual(counts, { proved: 1, failed: 1, skipped: 1 });
    const examples = parseReport(output, 'D.csproj').map(d => ({ ...d, ...describeIssue(d) }));
    assert.equal(examples.length, 2);
    assert.deepEqual(inlineLabels(examples), [{ line: 4, text: 'Fails when n = 0 (+1 more)' }]);
    assert.equal(statusText([{ counts }, { counts: { proved: 4 } }]),
        'Prove  $(check) 5 proved  $(error) 1 failed  $(warning) 1 skipped');
});

test('expected failures, bounded checks and unknown results never inflate proved totals', () => {
    assert.deepEqual(proofCounts([
        'ok   F (nint 64): fails, as it must: returns false at D::F',
        'ok   T (nint 64): skipped, as it must: unknown field',
        'ok   B (nint 64): proved for spans up to 32 items',
        'FAIL G (nint 64): relies on the contract of D::F, which is not proved',
        'FAIL H (nint 64): returns false at D::H: z3 says unknown [5000 ms]',
        'FAIL J (nint 64): z3 failed: 0 of 1 answered'
    ].join('\n')), { expected: 2, bounded: 1, undecided: 2, errors: 1 });
    assert.deepEqual(proofCounts('prove: error PROVE003: no specs'), { empty: 1 });
    assert.deepEqual(proofCounts(''), { errors: 1 });
    assert.match(statusText([{ counts: { errors: 1 } }]), /1 check error$/);
});

test('shim assumptions qualify full proofs without changing other outcomes', () => {
    const counts = proofCounts([
        'ok   F (nint 64): proved (with the contracts of C::F) (assuming Supplier 1.0 = Model.dll) [1 ms]',
        'ok   B (nint 64): proved for spans up to 2 items (assuming Supplier 1.0 = Model.dll) [1 ms]',
        'ok   T (nint 64): fails, as it must: returns false (assuming Supplier 1.0 = Model.dll) [1 ms]',
        'FAIL U (nint 64): returns false: z3 says unknown (assuming Supplier 1.0 = Model.dll) [1 ms]'
    ].join('\n'));
    assert.deepEqual(counts, { conditional: 1, bounded: 1, expected: 1, undecided: 1 });
    assert.match(statusText([{ counts }]), /1 conditional/);
});

test('an unproved object dependency is undecided and has no counterexample', () => {
    const reason = 'relies on the object checks in Callbacks::Invoke, which is not proved';
    assert.deepEqual(proofCounts('FAIL Run (nint 64): ' + reason), { undecided: 1 });
    const [d] = parseReport('D.cs(3,4): error PROVE001: Run (nint 64): ' + reason, 'D.csproj');
    assert.ok(d.warning);
    assert.match(describeIssue(d).message, /object initialization and invariants/);
    assert.equal(describeIssue(d).witness, undefined);
});

test('preserve the complete witness for hover and show a compact inline example', () => {
    const feedback = describeIssue(issue('breaks its Ensures (IL_0014) at Counter::next when n = 2147483647 (0x7FFFFFFF)'));
    assert.equal(feedback.message, 'next breaks its Ensures when n = 2147483647 (0x7FFFFFFF)');
    const example = { line: 6, witness: feedback.witness };
    assert.deepEqual(inlineLabels([example, example]), [{ line: 6, text: 'Fails when n = 2147483647' }]);
    assert.match(inlineLabels([{ line: 0, witness: 'text = ' + 'x'.repeat(100) }])[0].text, /…$/);
    assert.equal(describeIssue(issue('throws at D::next')).witness, undefined);
});

test('undecided obligations stay warnings even with timeout and helper hints', () => {
    const reason = 'could not decide its Ensures (IL_000b) at D::next. Z3 returned unknown. '
        + 'Try increasing --timeout (currently 2 s per query). Repeatedly inlined D::read (8 times).';
    for (const prefix of ['', 'should fail but ']) {
        const result = prefix + reason;
        assert.equal(proofCounts('FAIL next (nint 64): ' + result).undecided, 1);
        const [d] = parseReport('D.cs(3,4): error PROVE001: next (nint 64): ' + result, 'D.csproj');
        assert.ok(d.warning);
        assert.match(describeIssue(d).message, /undecided/);
        assert.equal(describeIssue(d).witness, undefined);
    }
});

test('warnings retain the original reason and never invent a counterexample', () => {
    for (const [reason, explanation] of [
        ['new Microsoft.FSharp.Core.PrintfFormat\u00605::.ctor', 'F# formatting'],
        ['a call to System.Console::WriteLine(String)Void', 'System.Console.WriteLine'],
        ['the static constructor of Config', 'initialization of Config'],
        ['try blocks in Demo::next', 'Exception handling'],
        ['native Zero does not run catch handlers', 'Native Zero'],
        ['exception filter in Demo::next', 'Exception handling'],
        ['an unfamiliar reason (when x = y)', 'unchecked']
    ]) {
        const { message, witness } = describeIssue(issue('skipped: ' + reason));
        assert.ok(message.includes(explanation));
        assert.ok(message.endsWith(reason));
        assert.equal(witness, undefined);
    }
    const [d] = parseReport('D.cs(3,4): error PROVE001: next (nint 64): throws at D::next: z3 says unknown', 'D.csproj');
    assert.ok(d.warning);
    assert.match(describeIssue(d).message, /undecided/);
});

test('rendering anchors one label to the end of a saved line and clears stale decorations', () => {
    const { renderExamples } = require('../presentation');
    const end = { line: 4, character: 47 };
    let enabled = true, options;
    const vscode = {
        workspace: { getConfiguration: () => ({ get: () => enabled }) },
        Range: class { constructor(start, end) { this.start = start; this.end = end; } }
    };
    const editor = {
        document: { lineCount: 6, isDirty: false, lineAt: line => {
            assert.equal(line, 4);
            return { range: { end } };
        } },
        setDecorations: (_, items) => { options = items; }
    };
    const items = inlineLabels([{ line: 4, witness: 'n = 2147483647' }, { line: 10, witness: 'old' }]);
    const render = () => renderExamples(vscode, editor, {}, items);
    render();
    assert.equal(options.length, 1);
    assert.equal(options[0].range.start, end);
    assert.equal(options[0].range.end, end);
    assert.equal(options[0].renderOptions.after.contentText, 'Fails when n = 2147483647');
    enabled = false;
    render();
    assert.deepEqual(options, []);
    enabled = true;
    render();
    assert.equal(options.length, 1);
    editor.document.isDirty = true;
    render();
    assert.deepEqual(options, []);
    editor.document.version = 5;
    renderExamples(vscode, editor, {}, items, 5);
    assert.equal(options.length, 1);
    renderExamples(vscode, editor, {}, items, 4);
    assert.deepEqual(options, []);
});
