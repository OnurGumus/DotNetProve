'use strict';

function proofKind({ ok, proved }, result) {
    if (ok) {
        if (result.startsWith('proved for spans up to ')) return 'bounded';
        if (!result.startsWith('proved')) return 'expected';
        // A shim can satisfy the check without earning a proof badge.
        // Plain summary lines carry the assumptions in the message.
        return proved === false || result.includes(' (assuming ') || result.includes(' (conditional on ') ? 'conditional' : 'proved';
    }
    if (result.startsWith('skipped:')) return 'skipped';
    if (result.startsWith('z3 failed:')) return 'errors';
    return inconclusive(result) ? 'undecided' : 'failed';
}

// Each CLI result is one proof run. It may be followed by several source
// diagnostics, or none for a successful proof. Never infer success from silence.
function proofCounts(output) {
    const counts = {};
    const add = key => { counts[key] = (counts[key] || 0) + 1; };
    for (const row of output.split(/\r?\n/)) {
        const match = /^(ok|FAIL)\s+.+? \(nint \d+\): (.+)$/.exec(row);
        if (!match) continue;
        const [, verdict, result] = match;
        add(proofKind({ ok: verdict === 'ok' }, result));
    }
    if (/^.*: error PROVE003:/m.test(output)) add('empty');
    if (!Object.keys(counts).length) add('errors');
    return counts;
}

function addCounts(total, counts) {
    for (const [key, value] of Object.entries(counts)) total[key] = (total[key] || 0) + value;
}

function statusText(results) {
    const total = {};
    for (const { counts } of results) addCounts(total, counts);
    const parts = [];
    for (const [key, label, icon] of [
        ['proved', 'proved', 'check'], ['failed', 'failed', 'error'], ['skipped', 'skipped', 'warning'],
        ['undecided', 'undecided', 'question'], ['bounded', 'bounded', 'info'],
        ['conditional', 'conditional', 'info'], ['expected', 'expected', 'beaker'], ['empty', 'without proofs', 'warning'],
        ['errors', 'check error' + (total.errors === 1 ? '' : 's'), 'warning']
    ]) {
        if (total[key]) parts.push('$(' + icon + ') ' + total[key] + ' ' + label);
    }
    return 'Prove  ' + parts.join('  ');
}

function inconclusive(result) {
    return result.startsWith('relies on the contract of ') || result.startsWith('relies on the object checks in ')
        || /^(?:should fail but )?could not decide .*\. Z3 returned unknown\./.test(result)
        || /: z3 says unknown(?: \(when .*\))?(?: \(assuming .*\))?(?: \[\d+ ms\])?$/.test(result);
}

function skippedReason(reason) {
    if (reason.includes('Microsoft.FSharp.Core.PrintfFormat'))
        return 'This F# formatting call is unsupported. Try printing a literal or a single int with %A, %d or %i.';
    const initializer = /^the static constructor of (.+)$/.exec(reason);
    if (initializer)
        return 'DotNetProve cannot verify the initialization of ' + initializer[1] + '. Check its static fields and constructor.';
    if (reason.startsWith('static field '))
        return 'DotNetProve cannot assume this static field stays constant. Consider passing its value as an argument.';
    if (reason.startsWith('IL '))
        return 'The compiler emitted an instruction that DotNetProve cannot analyze (' + reason.split(' ')[1] + ').';
    const call = /^(?:a (?:virtual )?call to |new )([^(, ]+)/.exec(reason);
    if (call) {
        const name = call[1].replace(/::\.ctor$/, ' constructor').replace(/::/g, '.').replace(/\x60\d+/g, '');
        return 'DotNetProve cannot analyze ' + name + '. Try checking the calculation separately from this call.';
    }
    if (reason.startsWith('a value of type ') || reason.startsWith('a local of type '))
        return 'DotNetProve cannot model the type ' + reason.split(' of type ')[1] + ' in this method.';
    if (reason.includes('native Zero does not run catch handlers'))
        return 'Native Zero skips ordinary catch handlers. Check the failure path on the selected target.';
    if (reason.includes('try blocks in ') || reason.startsWith('exception filter in '))
        return 'Exception handling in this method is outside the supported subset. Check the protected calculation separately.';
    return 'DotNetProve could not verify this method. The contract remains unchecked.';
}

// Keep the original report in Output. Translate only known results and use
// the exact input supplied by the prover, without guessing a return value.
function describeIssue(issue) {
    const { message, code } = issue;
    const parsed = /^(.+?) \(nint \d+\): (.+)$/.exec(message);
    if (code !== 'PROVE001' || !parsed) return { message };
    const [, method, result] = parsed;
    if (result.startsWith('skipped: ')) {
        const reason = result.slice('skipped: '.length);
        return { message: 'Proof skipped for ' + method + '. ' + skippedReason(reason) + '\n' + reason };
    }
    if (inconclusive(result)) {
        const detail = result.startsWith('relies on the object checks in ') ? 'Check the object initialization and invariants this method depends on.'
            : result.startsWith('relies on') ? 'Check the contract this method depends on.'
            : 'Z3 could not decide the proof. If it timed out, try increasing dotnetProve.timeout.';
        return { message: 'Proof undecided for ' + method + '. ' + detail + '\n' + result };
    }
    if (result.startsWith('should fail but ') || result.startsWith('z3 failed:')) return { message };
    const marker = result.indexOf(' when ');
    if (marker < 0) return { message };
    const witness = result.slice(marker + 6);
    const cause = result.slice(0, marker).replace(/ \(IL_[0-9a-f]+\)/gi, '').replace(/ IL_[0-9a-f]+$/i, '');
    const at = cause.lastIndexOf(' at ');
    if (at < 0) return { message };
    const location = cause.slice(at + 4);
    const where = location.endsWith('::' + method) ? '' : ' at ' + location;
    return { message: method + ' ' + cause.slice(0, at) + where + ' when ' + witness, witness };
}

function inlineLabels(items) {
    const lines = new Map();
    for (const { line, witness } of items) {
        if (!witness) continue;
        if (!lines.has(line)) lines.set(line, new Set());
        lines.get(line).add(witness);
    }
    return [...lines].map(([line, inputs]) => {
        const first = inputs.values().next().value;
        const compact = first.replace(/(-?\d+) \(0x[0-9a-f]+\)(?=, |$)/gi, '$1');
        const short = compact.length > 64 ? compact.slice(0, 63) + '…' : compact;
        const more = inputs.size > 1 ? ' (+' + (inputs.size - 1) + ' more)' : '';
        return { line, text: 'Fails when ' + short + more };
    });
}

function renderExamples(vscode, editor, decoration, items, version) {
    const doc = editor.document;
    const current = doc.isDirty ? version !== undefined && doc.version === version : version === undefined;
    const enabled = current && vscode.workspace.getConfiguration('dotnetProve', doc.uri).get('inlineCounterexamples');
    const options = [];
    if (enabled && items) {
        for (const { line, text } of items) {
            if (line >= doc.lineCount) continue;
            const end = doc.lineAt(line).range.end;
            options.push({ range: new vscode.Range(end, end), renderOptions: { after: { contentText: text } } });
        }
    }
    editor.setDecorations(decoration, options);
}

module.exports = { addCounts, proofCounts, proofKind, statusText, describeIssue, inlineLabels, renderExamples, inconclusive };
