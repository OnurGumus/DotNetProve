'use strict';

const path = require('node:path');
const { checkProject } = require('./check');
const { discover, ignored } = require('./workspace');
const { declaration } = require('./codeLens');
const { codeLines } = require('./folding');
const { inferenceEdit, preservesIssues } = require('./quickFix');

const review = 'dotnetProve.reviewContracts';

// Each attribute stands on its own. Keep a proposed guard and the guarantees
// that depend on it together. Require agreement across all project targets.
function proposals(result) {
    const groups = new Map();
    for (const row of result.discoveries) {
        const key = JSON.stringify([row.file, row.assembly, row.method, row.line]);
        if (!groups.has(key)) groups.set(key, []);
        groups.get(key).push(row);
    }
    const items = [];
    for (const rows of groups.values()) {
        if (rows.length !== result.runCount || new Set(rows.map(r => r.run)).size !== result.runCount) continue;
        const first = rows[0];
        const clauses = row => row.suggestions.filter(s => s.startsWith('Contract.'));
        const choices = first.suggestions.filter(s => s.startsWith('[') && rows.every(r => r.suggestions.includes(s)))
            .map(s => [s]);
        const body = clauses(first);
        if (body.length && rows.every(r => JSON.stringify(clauses(r)) === JSON.stringify(body))) choices.push(body);
        const advice = (first.advice ?? []).filter(a => rows.every(row =>
            row.advice?.some(b => a.level === b.level && a.text === b.text)));
        if (choices.length || advice.length)
            items.push({ ...first, choices, advice, callers: Math.max(...rows.map(r => r.callers)) });
    }
    return items;
}

function proposalEdit(text, method, choice) {
    if (method.advice?.some(a => choice.includes(a.text))) return;
    if (!choice[0].startsWith('[')) return inferenceEdit(text, { ...method, suggestions: choice });
    const fs = /\.fs$/i.test(method.file);
    const lines = codeLines(text, fs);
    const header = declaration(lines, method, fs);
    if (header === undefined) return;
    const sourceLines = text.split(/\r?\n/);
    const raw = sourceLines[header];
    // A private build can omit an attribute enabled in another configuration.
    // Avoid adding a duplicate across a conditional attribute block.
    if (!fs && /^\s*#endif\b/.test(sourceLines[header - 1])) return;
    // Reject a declaration sharing its line with other statements, an
    // attribute list, a comment or the beginning of a containing type.
    const prefix = raw.split('(')[0];
    if (fs ? !/^\s*let\s+(?:(?:internal|private|inline|rec)\s+)*\w+\b/.test(raw)
        : /[{};=/#]/.test(prefix) || prefix.trimStart().startsWith('[') || !/^\s*[\w.<>?,\[\] \t]+\s+\w+\s*\(/.test(raw)) return;
    const attr = choice[0].replace('Pure', fs ? 'global.System.Diagnostics.Contracts.Pure' : 'global::System.Diagnostics.Contracts.Pure');
    const insert = raw.match(/^\s*/)[0] + attr + (text.includes('\r\n') ? '\r\n' : '\n');
    const changed = text.split('\n');
    changed[header] = insert + changed[header];
    return { line: header, column: 0, endColumn: 0, insert, text: changed.join('\n') };
}

function reviewEntries(item) {
    const entries = item.choices.map(choice => ({
        item, choice, priority: choice[0].startsWith('Contract.') ? 0 : 2,
        detail: choice[0].startsWith('Contract.Requires') ?
            'Safety condition · review external callers · ' + item.callers + ' direct caller(s) checked in this assembly'
            : 'Proved for the current implementation'
    }));
    const hints = item.advice.filter(a => a.level === 'Suggested').map(a => a.text);
    const notes = item.advice.filter(a => a.level !== 'Suggested').map(a => a.level + ' · ' + a.text);
    if (hints.length || notes.length) entries.push({
        item, choice: hints.length ? hints : notes, readOnly: true,
        priority: item.advice.some(a => a.level === 'Refuted') ||
            hints.some(h => !/ != null\);$|not \(isNull \w+\)\)$/.test(h)) ? 1 : hints.length ? 4 : 3,
        detail: hints.length ? ['Suggested · unverified · check input restrictions and return values on every branch', ...notes].join('\n')
            : 'Review only · no edit proposed'
    });
    return entries;
}

function verifiedProposal(before, after, method, edit) {
    const matches = after.proofs.filter(p => p.assembly === method.assembly && p.method === method.method);
    if (matches.length !== before.runCount || after.runCount !== before.runCount ||
        new Set(matches.map(p => p.run)).size !== before.runCount || matches.some(p => !p.proved)) return false;
    const same = (a, b) => a.run === b.run && a.assembly === b.assembly && a.method === b.method && a.width === b.width;
    return before.proofs.every(p => after.proofs.some(q => same(p, q) && (!p.ok || q.ok) && (!p.proved || q.proved)))
        && preservesIssues(before, after, method.file, edit);
}

function registerDiscovery(vscode, context, roots, source, settings, log, watcher) {
    const { workspace, window, commands, languages } = vscode;
    const changed = new vscode.EventEmitter();
    let session, captured, items = [];
    function clear() {
        session?.abort();
        session = undefined;
        captured = undefined;
        items = [];
        changed.fire();
    }
    function invalidate(uri) {
        if (session && !ignored.test(workspace.asRelativePath(uri, false))) clear();
    }
    function check(project, snapshots, signal, suggest, onDiscovery) {
        return checkProject({
            project, snapshots, suggest, log, extension: context.extensionPath,
            cache: path.join(context.storageUri.fsPath, 'discovery'),
            timeout: settings().get('timeout'), proofCache: suggest && settings().get('proofCache'), restoreMissingAssets: false,
            suggestBudget: settings().get('suggestBudget'), onDiscovery,
            suggestNullChecks: settings().get('suggestNullChecks'),
            signal: AbortSignal.any([signal, AbortSignal.timeout(settings().get('projectTimeout') * 1000)])
        });
    }
    async function show(list) {
        const current = session;
        if (!current || !list.length) return;
        const entries = list.flatMap(reviewEntries).sort((a, b) => a.priority - b.priority).map(entry => ({
            ...entry, label: entry.item.name + '   ' + entry.choice[0],
            description: workspace.asRelativePath(entry.item.file) + ':' + (entry.item.line + 1)
        }));
        const selected = await window.showQuickPick(entries, { title: 'DotNetProve · Review contracts', matchOnDescription: true });
        if (!selected || current !== session) return;
        const { item, choice } = selected;
        const doc = await workspace.openTextDocument(vscode.Uri.file(item.file));
        const editor = await window.showTextDocument(doc);
        if (current !== session) return;
        const version = doc.version;
        const edit = !selected.readOnly && !item.manual && proposalEdit(doc.getText(), item, choice);
        const here = new vscode.Range(item.line, 0, item.line, 0);
        editor.revealRange(here);
        const action = await window.showInformationMessage('Review ' + item.name, {
            modal: true, detail: [choice.join('\n'), selected.detail,
                /NoAlloc|NoEscape/.test(choice[0]) ? 'The project needs the corresponding attribute definition from Prove.cs or Prove.fs.' : '',
                edit ? 'Apply will recheck the edit and leave it unsaved.' : 'Copy only.'].filter(Boolean).join('\n\n')
        }, ...(edit ? ['Apply'] : []), 'Copy');
        if (action === 'Copy') return vscode.env.clipboard.writeText(choice.join('\n'));
        if (!edit || action !== 'Apply' || current !== session || doc.version !== version) return;
        try {
            const snapshots = new Map(item.snapshots);
            snapshots.set(item.file, edit.text);
            const after = await window.withProgress({ location: vscode.ProgressLocation.Notification,
                title: 'DotNetProve · Verifying proposed edit' }, () => check(item.project, snapshots, current.signal, false));
            if (current !== session || doc.version !== version || doc.isClosed) return;
            if (!verifiedProposal(item.before, after, item, edit)) {
                return window.showWarningMessage('DotNetProve could not verify the proposed edit on every target. No changes made.');
            }
            const range = new vscode.Range(edit.line, 0, edit.line, edit.endColumn);
            if (!await editor.edit(builder => builder.replace(range, edit.insert)))
                window.showWarningMessage('The document changed. Run Discover Contracts again.');
        } catch (error) {
            if (!current.signal.aborted) window.showWarningMessage('No changes made. ' + error.message);
        }
    }
    async function run() {
        clear();
        const current = session = new AbortController();
        const snapshots = new Map(workspace.textDocuments.filter(d => d.isDirty && source(d.uri))
            .map(d => [d.uri.fsPath, d.getText()]));
        captured = snapshots;
        let failed = 0;
        const projects = new Map();
        await window.withProgress({ location: vscode.ProgressLocation.Notification,
            title: 'DotNetProve · Discovering contracts', cancellable: true }, async (progress, token) => {
            const cancel = token.onCancellationRequested(() => { if (current === session) clear(); });
            try {
                const folders = roots();
                const files = await discover(folders, new Set(folders), log, () => current.signal.aborted);
                for (const project of files.filter(f => /\.[cf]sproj$/i.test(f)).sort()) {
                    if (current.signal.aborted) return;
                    progress.report({ message: workspace.asRelativePath(project) });
                    try {
                        const before = await check(project, snapshots, current.signal, true, row => {
                            if (current !== session || !source(vscode.Uri.file(row.file))) return;
                            const [item] = proposals({ runCount: 1, discoveries: [row] });
                            if (!item) return;
                            // Early results and interrupted projects are always copy-only.
                            items.push({ ...item, project, snapshots, manual: true });
                            changed.fire();
                        });
                        projects.set(project, before);
                    } catch (error) {
                        if (current.signal.aborted) return;
                        failed++;
                        log(project + ' — ' + error.message);
                    }
                }
            } finally { cancel.dispose(); }
        });
        if (current !== session) return;
        items = items.filter(item => !projects.has(item.project));
        for (const [project, before] of projects) {
            for (const item of proposals(before)) {
                // A linked file can affect several projects. A single preview
                // cannot verify that edit for every owner.
                if (!before.inputs.has(item.file) || !source(vscode.Uri.file(item.file))) continue;
                const shared = [...projects.values()].some(r => r !== before && r.inputs.has(item.file));
                items.push({ ...item, project, before, snapshots, manual: shared || failed > 0 });
            }
        }
        changed.fire();
        if (failed) window.showWarningMessage('DotNetProve could not check ' + failed + ' project(s). See DotNetProve Output.');
        if (items.length) return show(items);
        if (!failed) window.showInformationMessage('DotNetProve found no contract suggestions in supported methods.');
    }
    context.subscriptions.push(changed, { dispose: clear },
        commands.registerCommand('dotnetProve.discoverContracts', run),
        commands.registerCommand(review, (file, version, line) => {
            const doc = workspace.textDocuments.find(d => d.uri.fsPath === file && d.version === version);
            if (doc) return show(items.filter(item => item.file === file && item.line === line));
        }),
        workspace.onDidChangeTextDocument(e => { if (e.contentChanges.length && source(e.document.uri)) clear(); }),
        workspace.onDidCloseTextDocument(doc => { if (captured?.has(doc.uri.fsPath)) clear(); }),
        workspace.onDidChangeWorkspaceFolders(clear),
        watcher.onDidChange(invalidate), watcher.onDidCreate(invalidate), watcher.onDidDelete(invalidate),
        languages.registerCodeLensProvider({ scheme: 'file', pattern: '**/*.{cs,fs}' }, {
            onDidChangeCodeLenses: changed.event,
            provideCodeLenses(doc) {
                if (!settings().get('codeLens')) return [];
                const file = doc.uri.fsPath, fs = /\.fs$/i.test(file), result = [];
                const rows = items.filter(item => item.file === file);
                if (!rows.length) return [];
                const lines = codeLines(doc.getText(), fs);
                for (const row of rows) {
                    const line = declaration(lines, row, fs) ?? row.line;
                    const hints = row.advice.some(a => a.level === 'Suggested');
                    const n = row.choices.flat().length;
                    const title = hints && n ? 'Contracts and unverified suggestions' : hints ? 'Unverified suggestions' : !n ? 'Proof notes'
                        : n + ' suggested contract' + (n === 1 ? '' : 's');
                    result.push(new vscode.CodeLens(new vscode.Range(line, 0, line, 0), {
                        command: review, title: title + ' · Review',
                        tooltip: reviewEntries(row).map(e => e.detail + '\n' + e.choice.join('\n')).join('\n\n'),
                        arguments: [file, doc.version, row.line]
                    }));
                }
                return result;
            }
        }));
    return clear;
}

module.exports = { registerDiscovery, proposals, proposalEdit, verifiedProposal, reviewEntries };
