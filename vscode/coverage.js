'use strict';

const { contractRanges } = require('./folding');

const command = 'dotnetProve.toggleCoverage';
const titles = {
    proved: 'All mapped points covered by unconditional checks',
    partial: 'Partial, conditional or bounded coverage',
    unknown: 'No confirmed proof coverage',
    failed: 'Proof violation reported here'
};

// Keep every point from each target. A hit on one arm of a single-line
// expression or in just one framework must not turn the entire line green.
function coverageByFile(results) {
    const files = new Map();
    const failures = [];
    for (const [project, { coverage, issues, versions }] of results) {
        for (const issue of issues) if (issue.lineFailure) failures.push({ issue, version: versions?.get(issue.file) });
        if (!coverage?.length) continue;
        for (const { file, line, hits, target, notes, declaration, widths, branches = [] } of coverage) {
            if (!files.has(file)) files.set(file, { versions: new Set(), lines: new Map(), unmapped: 0, coveredUnmapped: 0 });
            const entry = files.get(file);
            entry.versions.add(versions?.get(file));
            if (!entry.lines.has(line)) entry.lines.set(line, { total: 0, proved: 0, branches: 0, coveredBranches: 0, details: new Set() });
            const row = entry.lines.get(line);
            const proved = evidence => widths.every(width => evidence.some(hit => hit.width === width && hit.kind === 'proved'));
            for (const branch of branches) {
                if (branch.unmapped) {
                    entry.unmapped++;
                    if (proved(branch.hits)) entry.coveredUnmapped++;
                    for (const note of branch.notes ?? []) (entry.unmappedNotes ??= new Set()).add(note);
                } else {
                    row.branches++;
                    if (proved(branch.hits)) row.coveredBranches++;
                    for (const note of branch.notes ?? []) (row.notes ??= new Set()).add(note);
                }
            }
            if (declaration) continue;
            row.total++;
            if (proved(hits)) row.proved++;
            for (const hit of hits) {
                const evidence = hit.analysis ? hit.analysis + ' analysis' : 'Symbolic path';
                row.details.add(evidence + ' · ' + hit.method + ' · ' + hit.kind + ' · ' + hit.width + '-bit · ' + (target || project));
                if (hit.analysis) (row.notes ??= new Set()).add('Static analysis checks possible flows. It does not establish runtime reachability.');
                else (row.notes ??= new Set()).add('Symbolic paths can rely on contracts that allow more outcomes than the implementation produces.');
                if (hit.assumption) row.notes.add(hit.assumption);
            }
            for (const note of notes ?? []) (row.notes ??= new Set()).add(note);
        }
    }
    // A caller can fail inside a referenced project whose points arrive later.
    for (const { issue, version } of failures) {
        const entry = files.get(issue.file);
        const row = entry?.lines.get(issue.violation?.range?.line ?? issue.line);
        if (row) {
            entry.versions.add(version);
            row.failed = true;
            row.coveredBranches = 0;
        }
    }
    return files;
}

// Reuse the folding parser so a contract on the same line as executable
// code never hides that line. Retain diagnostics even on excluded clauses.
const clauses = new WeakMap();
function contractLines(doc) {
    const cached = clauses.get(doc);
    if (cached && cached.version === doc.version) return cached.lines;
    const lines = new Set();
    for (const { start, end } of contractRanges(doc.getText(), /\.fs$/i.test(doc.fileName), true))
        for (let i = start; i <= end; i++) lines.add(i);
    clauses.set(doc, { version: doc.version, lines });
    return lines;
}

function visibleLines(entry, doc) {
    const rows = [];
    if (!entry || entry.versions.size !== 1 || !entry.versions.has(doc.isDirty ? doc.version : undefined)) return rows;
    const contracts = contractLines(doc);
    for (const [line, row] of entry.lines) {
        const contract = row.total === 0 || contracts.has(line);
        if (contract && !row.failed) continue;
        if (!Number.isInteger(line) || line < 0 || line >= doc.lineCount) continue;
        const kind = row.failed ? 'failed' : row.proved === row.total ? 'proved' : row.details.size ? 'partial' : 'unknown';
        rows.push({ line, kind, contract, ...row });
    }
    return rows;
}

function lineCoverage(vscode, context, settings, recheck) {
    const { window, commands } = vscode;
    const markers = new Map(Object.keys(titles).map(kind => [kind, window.createTextEditorDecorationType({
        gutterIconPath: vscode.Uri.file(context.asAbsolutePath('coverage/' + kind + '.svg')),
        gutterIconSize: 'contain', isWholeLine: true
    })]));
    const status = window.createStatusBarItem(vscode.StatusBarAlignment.Left, -1);
    status.command = command;
    let files = new Map();
    const decorated = new WeakSet();

    function rows(editor) {
        const doc = editor.document;
        return doc.uri.scheme === 'file' ? visibleLines(files.get(doc.uri.fsPath), doc) : [];
    }

    function refreshStatus() {
        const lines = window.activeTextEditor ? rows(window.activeTextEditor).filter(row => !row.contract) : [];
        if (!lines.length) return status.hide();
        const proved = lines.filter(row => row.kind === 'proved').length;
        status.text = '$(shield) ' + proved + '/' + lines.length + ' lines';
        const entry = files.get(window.activeTextEditor.document.uri.fsPath);
        const branches = lines.reduce((sum, row) => sum + row.branches, entry.unmapped);
        if (branches) {
            const covered = lines.reduce((sum, row) => sum + row.coveredBranches, entry.coveredUnmapped);
            status.text += ' · ' + covered + '/' + branches + ' branches';
        }
        status.tooltip = 'Proof coverage in this file · ' + Math.floor(100 * proved / lines.length) +
            '% of mapped lines excluding standalone Requires, Ensures and Assume\nGreen lines have unconditional symbolic or static analysis coverage at each mapped point.' +
            '\nCoverage does not measure specification strength. Click to turn off.';
        for (const note of entry.unmappedNotes ?? []) status.tooltip += '\nUnmapped branch · ' + note;
        status.show();
    }

    const active = window.onDidChangeActiveTextEditor(refreshStatus);
    // A view preference belongs to this workspace, even when VS Code has
    // not yet registered the updated extension's configuration schema.
    const key = 'lineCoverage';
    const defaultValue = () => settings().get(key, false);
    const enabled = () => context.workspaceState.get(key) ?? defaultValue();
    const toggle = commands.registerCommand(command, async () => {
        const next = !enabled();
        await context.workspaceState.update(key, next === defaultValue() ? undefined : next);
        recheck();
        return next;
    });
    return {
        enabled,
        resetPreference() { return context.workspaceState.update(key, undefined); },
        update(results) { files = coverageByFile(results); },
        decorate(editors) {
            for (const editor of editors) {
                if (!/\.[cf]s$/i.test(editor.document.fileName)) continue;
                if (!files.has(editor.document.uri.fsPath) && !decorated.has(editor)) continue;
                const options = new Map([...markers.keys()].map(kind => [kind, []]));
                for (const { line, kind, total, proved, details, notes, branches, coveredBranches } of rows(editor)) {
                    const hoverMessage = new vscode.MarkdownString();
                    hoverMessage.appendText(titles[kind] + ' · ' + proved + '/' + total + ' points with unconditional coverage');
                    if (branches) hoverMessage.appendText('\n' + coveredBranches + '/' + branches + ' branch outcomes covered');
                    for (const detail of details) hoverMessage.appendText('\n' + detail);
                    for (const note of notes ?? []) hoverMessage.appendText('\n' + note);
                    options.get(kind).push({ range: editor.document.lineAt(line).range, hoverMessage });
                }
                if (files.has(editor.document.uri.fsPath)) decorated.add(editor);
                else decorated.delete(editor);
                for (const [kind, marker] of markers) editor.setDecorations(marker, options.get(kind));
            }
            refreshStatus();
        },
        dispose() {
            for (const item of [...markers.values(), status, active, toggle]) item.dispose();
        }
    };
}

module.exports = { lineCoverage, coverageByFile, visibleLines };
