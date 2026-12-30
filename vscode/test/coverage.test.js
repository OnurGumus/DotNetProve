'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const path = require('node:path');
const { parseReport } = require('../check');
const { coverageByFile, visibleLines, lineCoverage } = require('../coverage');

const file = path.resolve('Pricing.cs');
const doc = { fileName: file, getText: () => '', uri: { scheme: 'file', fsPath: file }, lineCount: 12, lineAt: line => ({ range: { line } }) };
const point = line => ({ file, line });
function run(points, checks, target = 'net10.0', widths = [checks[0]?.width ?? 64], declarations = [], branches = []) {
    const coverage = [];
    const issues = parseReport(['PROVE_COVERAGE ' + JSON.stringify({ points: points.map(point), widths, declarations, branches }),
        ...checks.map(check => 'PROVE_EDITOR ' + JSON.stringify({
            method: 'Pricing::Charge(Int32)Int32', width: 64, ok: true, proved: true, result: 'proved', ...check
        }))
    ].join('\n'), 'Pricing.csproj', [], 'run', [], target, [], coverage);
    return { issues, coverage };
}
const rows = (...results) => visibleLines(coverageByFile(results.entries()).get(file), doc);

test('line coverage aggregates points by build and requires full evidence for green', () => {
    const a = run([1, 2, 2, 3, 4, 5, 6], [
        { reached: [0, 1, 3] },
        { reached: [4], proved: false, result: 'proved (conditional on a trusted contract)' },
        { reached: [5], proved: false, result: 'proved for spans up to 4 items' },
        { reached: [6], ok: false, result: 'skipped: timeout' }
    ]);
    const b = run([1, 3], [{ reached: [0], width: 32 }], 'net9.0');
    const lines = rows(a, b);
    assert.deepEqual(lines.map(l => l.kind), ['proved', 'partial', 'partial', 'partial', 'partial', 'unknown']);
    assert.equal(lines[0].details.size, 2);
    assert.match([...lines[0].details][1], /32-bit · net9.0/);
    assert.match([...lines[3].details][0], /conditional/);
    assert.match([...lines[4].details][0], /bounded/);
});

test('undecided paths explain gaps without granting line or branch evidence', () => {
    const result = run([1, 2, 3], [{ reached: [0], undecidedPoints: [-1, 1] }],
        'net10.0', [64], [], [{ point: 0 }]);
    const [decision, arm, untouched] = rows(result);
    assert.equal(decision.kind, 'proved');
    assert.equal(decision.coveredBranches, 0);
    assert.equal(arm.kind, 'unknown');
    assert.equal(untouched.notes, undefined);
    for (const row of [decision, arm])
        assert.match([...row.notes].join(' '), /Pricing::Charge.*64-bit.*coverage budget/);
});

test('only a counterexample at this line overrides a proof, never a skipped or expected result', () => {
    const result = run([3, 4, 5], [
        { reached: [0, 1] }, { result: 'fails, as it must: returns false', reached: [2] }
    ]);
    result.issues = parseReport([
        file + '(3,2): error PROVE001: Charge (nint 64): returns false at Pricing::Charge',
        'PROVE_FAILURE',
        file + '(4,2): error PROVE001: Other (nint 64): skipped: unsupported call'
    ].join('\n'), 'Pricing.csproj');
    assert.deepEqual(rows(result).map(l => l.kind), ['failed', 'proved', 'unknown']);
    assert.deepEqual(rows(run([], [])), []);
});

test('gutter and status clear together on edits and only return for a matching snapshot', () => {
    const result = run([3, 4], [{ reached: [0], undecidedPoints: [-1] }],
        'net10.0', [64], [], [{ point: 0, unmapped: true }]);
    const decorations = {};
    const editor = { document: { ...doc }, setDecorations: (marker, options) => { decorations[marker.gutterIconPath] = options; } };
    const status = { show() { this.visible = true; }, hide() { this.visible = false; } };
    const vscode = {
        window: {
            activeTextEditor: editor, createTextEditorDecorationType: options => options,
            createStatusBarItem: () => status, onDidChangeActiveTextEditor() {}
        },
        commands: { registerCommand() {} }, StatusBarAlignment: {}, Uri: { file: p => p },
        MarkdownString: class { value = ''; appendText(text) { this.value += text; } }
    };
    const ui = lineCoverage(vscode, { asAbsolutePath: p => p });
    const refresh = () => { ui.update([result].entries()); ui.decorate([editor]); };
    refresh();
    assert.match(status.text, /1\/2 lines/);
    assert.match(status.tooltip, /Unmapped branch · Pricing::Charge.*coverage budget/);
    assert.match(decorations['coverage/proved.svg'][0].hoverMessage.value, /Pricing::Charge/);
    assert.doesNotMatch(decorations['coverage/proved.svg'][0].hoverMessage.value, /coverage budget/);
    Object.assign(editor.document, { isDirty: true, version: 3 });
    refresh();
    assert.equal(status.visible, false);
    assert.deepEqual(Object.values(decorations).flat(), []);
    result.versions = new Map([[file, 3]]);
    refresh();
    assert.equal(status.visible, true);
    editor.document.version++;
    refresh();
    assert.equal(status.visible, false);
});

test('standalone contracts are excluded from the line count while a failing clause stays visible', () => {
    const result = run([1, 2, 3, 4, 5], [{ reached: [3, 4] }]);
    result.issues = parseReport(file + '(2,1): error PROVE001: Charge (nint 64): breaks its Ensures at Pricing::Charge when n = 1\nPROVE_FAILURE',
        'Pricing.csproj');
    const entry = coverageByFile([[file, result]]).get(file);
    const text = `Contract.Requires(n >= 0);
Contract.Ensures(
    Contract.Result<int>() > 0);
Contract.Requires(n < 100); return n;
return n;`;
    const marked = visibleLines(entry, { ...doc, getText: () => text });
    assert.deepEqual(marked.map(r => [r.line, r.kind, r.contract]),
        [[1, 'failed', true], [3, 'proved', false], [4, 'proved', false]]);
    const fsDoc = { ...doc, fileName: 'Demo.fs', getText: () => 'Contract.Requires(n >= 0)\nn' };
    assert.deepEqual(visibleLines(entry, { ...fsDoc, lineCount: 2 }).map(r => r.line), [1]);
});

test('toggle works without registered settings and remembers the choice privately across reloads', async () => {
    const values = new Map();
    const context = {
        asAbsolutePath: p => p,
        workspaceState: { get: key => values.get(key), update: async (key, value) => values.set(key, value) }
    };
    let toggle, checks = 0, configured;
    const vscode = {
        commands: { registerCommand(name, handler) { toggle = handler; } },
        window: { createTextEditorDecorationType() {}, createStatusBarItem: () => ({}), onDidChangeActiveTextEditor() {} },
        Uri: { file: p => p }, StatusBarAlignment: {}
    };
    const settings = () => ({ get: (key, fallback) => configured ?? fallback,
        update() { assert.fail('Workspace settings must stay untouched'); } });
    const load = () => lineCoverage(vscode, context, settings, () => checks++);
    assert.equal(load().enabled(), false);
    assert.equal(await toggle(), true);
    const overlay = load();
    assert.equal(overlay.enabled(), true);
    assert.equal(await toggle(), false);
    assert.equal(checks, 2);
    configured = true;
    assert.equal(overlay.enabled(), true);
    assert.equal(await toggle(), false);
    await overlay.resetPreference();
    assert.equal(overlay.enabled(), true);
});

test('a failure in a referenced project wins in either build order', () => {
    const library = run([3], [{ reached: [0] }]);
    const caller = { coverage: [], issues: parseReport(
        file + '(3,2): error PROVE001: Bad (nint 64): divides by zero at Pricing::Charge\nPROVE_FAILURE', 'Caller.csproj') };
    assert.equal(rows(caller, library)[0].kind, 'failed');
    assert.equal(rows(library, caller)[0].kind, 'failed');
    caller.versions = new Map([[file, 2]]);
    assert.deepEqual(rows(caller, library), []);
});

test('declaration points are excluded and every requested width must have a proof', () => {
    const result = run([1, 2, 3], [{ reached: [1, 2] }, { width: 32, reached: [2] }],
        'net10.0', [32, 64], [0]);
    assert.deepEqual(rows(result).map(row => row.kind), ['partial', 'proved']);
});

test('a covered statement can have an uncovered branch at the same position', () => {
    const result = run([2], [{ reached: [0, -1] }], 'net10.0', [64], [], [{ point: 0 }, { point: 0 }, { point: 0, unmapped: true }]);
    const [line] = rows(result);
    assert.equal(line.kind, 'proved');
    assert.equal(line.coveredBranches, 1);
    assert.equal(line.branches, 2);
});
