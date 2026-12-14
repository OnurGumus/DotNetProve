'use strict';

const { checkProject } = require('./check');
const { codeLines } = require('./folding');
const { declaration } = require('./codeLens');

// Limit edits to a single, existing, non-empty interval. The failing input
// must be the matching endpoint of Int32, never an arbitrary model from Z3.
function overflowEdit(text, issue) {
    if (issue.warning || issue.code !== 'PROVE001' || !issue.proof || issue.line < 2) return;
    const lines = text.split(/\r?\n/);
    const fs = /\.fs$/i.test(issue.file);
    const post = /^\s*Contract\.Ensures\(\s*Contract\.Result<int>\(\)\s*([<>])\s*([A-Za-z_]\w*)\s*\)\s*;?\s*(?:\/\/.*)?$/.exec(lines[issue.line]);
    if (!post) return;
    const [, op, name] = post;
    const upper = op === '>';
    const limit = upper ? 'MaxValue' : 'MinValue';
    const bound = upper ? '2147483647' : '-2147483648';
    const method = /^(.+?) \(nint \d+\): breaks its Ensures .* when (\w+) = (-?\d+)(?: |$)/.exec(issue.message);
    if (!method || method[2] !== name || method[3] !== bound ||
        !issue.proof.method.endsWith('::' + method[1] + '(Int32)Int32')) return;
    // Share folding's comment handling. Skip only trivia, never a directive,
    // another precondition, an executable statement or a string literal.
    const code = codeLines(text, fs);
    function previousCode(index) {
        do { index--; } while (index >= 0 && !code[index]);
        return index;
    }
    const line = previousCode(issue.line);
    if (line < 1) return;
    const requires = /^(\s*Contract\.Requires\(\s*(\w+)\s*([<>]=?)\s*0)(\s*\)\s*;?\s*(?:\/\/.*)?)$/.exec(lines[line]);
    if (!requires || requires[2] !== name || requires[3][0] !== op) return;
    // No preceding assumptions that the new bound could make contradictory.
    const headerLine = previousCode(line);
    let header = code[headerLine];
    if (!fs && header === '{') header = code[previousCode(headerLine)] + ' {';
    const signature = fs ? /\blet\s+(?:private\s+)?(\w+)\s*\(\s*(\w+)\s*:\s*int\s*\)\s*(?::\s*int\s*)?=$/
        : /\bint\s+(\w+)\s*\(\s*int\s+(\w+)\s*\)\s*\{$/;
    const params = signature.exec(header);
    if (!params || params[1] !== method[1] || params[2] !== name) return;
    const condition = name + (upper ? ' < ' : ' > ') + (fs ? 'System.Int32.' : 'int.') + limit;
    const column = requires[1].length;
    const insert = ' && ' + condition;
    // Verify exactly the insertion VS Code will apply, even with mixed line endings.
    const original = text.split('\n');
    original[line] = original[line].slice(0, column) + insert + original[line].slice(column);
    return { line, column, insert, condition, text: original.join('\n') };
}

// Use the same PDB-to-declaration mapping as the lens. Support simple
// single-line expressions and block bodies. Never edit a guessed signature.
function inferenceEdit(text, method) {
    if (!method.suggestions?.length) return;
    const fs = /\.fs$/i.test(method.file);
    const lines = text.split(/\r?\n/);
    const code = codeLines(text, fs);
    const header = declaration(code, method, fs);
    if (header === undefined) return;
    const raw = lines[header];
    if (raw.trim() !== code[header] || /[#"{}]/.test(raw.replace(/\{\s*$/, ''))) return;
    const name = method.name;
    if (!/^[A-Za-z_]\w*$/.test(name)) return;
    const signature = fs ? /^\s*(?:let\s+(?:(?:private|internal|inline|rec)\s+)*|(?:static\s+)?member\s+(?:\w+\.)?)(\w+)\b[^=]*?=(.*)$/
        : /^\s*(?:(?:private|public|internal|protected|static|inline)\s+)*(?:int|long|bool|uint|ulong|void)\s+(\w+)\s*\([^()]*\)\s*(.*)$/;
    const match = signature.exec(raw);
    if (!match || match[1] !== name) return;
    const hasImport = code.some(s => fs ? s === 'open System.Diagnostics.Contracts'
        : /^(?:global\s+)?using System\.Diagnostics\.Contracts;$/.test(s));
    const qualifier = fs ? 'global.System.Diagnostics.Contracts.Contract.' : 'global::System.Diagnostics.Contracts.Contract.';
    const clauses = method.suggestions.map(s => hasImport ? s : s.replace(/\bContract\./g, qualifier));
    const eol = text.includes('\r\n') ? '\r\n' : '\n';
    const indent = raw.match(/^\s*/)[0];
    const body = indent + (indent.includes('\t') ? '\t' : '    ');
    let line = header, column = 0, endColumn = 0, insert;
    const expression = match[2].trim();
    if (expression && (fs || expression.startsWith('=>'))) {
        if (!fs && !/^=>\s*[^;{}]+;$/.test(expression)) return;
        const start = raw.slice(0, raw.length - match[2].length).trimEnd();
        const statements = fs ? [start, ...clauses.map(s => body + s), body + expression]
            : [start, indent + '{', ...clauses.map(s => body + s), body + (/\bvoid\b/.test(start) ? '' : 'return ') + expression.slice(2).trim(), indent + '}'];
        endColumn = raw.length;
        insert = statements.join(eol);
    } else {
        if (!fs && expression && expression !== '{') return;
        line++;
        if (!fs && !expression && code[line++] !== '{') return;
        if (line > method.line || !code[line] || code[line].startsWith('#')) return;
        // A standard argument guard is an implicit precondition only at entry.
        // Preserve that prefix and keep existing requirements before promises.
        while (/^(?:System\.)?(?:ArgumentNullException\.ThrowIfNull|ArgumentException\.ThrowIfNullOrEmpty|ArgumentOutOfRangeException\.ThrowIf(?:Negative|Zero))\([^;]*\);?$/.test(code[line])) line++;
        while (/^Contract\.Requires\([^;]*\);?$/.test(code[line])) line++;
        if (!code[line] || code[line].startsWith('#')) return;
        const pad = lines[line].match(/^\s*/)[0];
        if (fs && pad.length <= indent.length) return;
        insert = clauses.map(s => pad + s + eol).join('');
    }
    const changed = text.split('\n');
    changed[line] = insert + changed[line].slice(endColumn);
    const pre = method.suggestions.find(s => s.startsWith('Contract.Requires'));
    const title = pre ? 'Add verified contracts requiring ' + pre.slice(18).replace(/\);?$/, '')
        : 'Add verified postconditions';
    return { header, line, column, endColumn, insert, title, text: changed.join('\n') };
}

const identity = p => JSON.stringify([p.run, p.assembly, p.method, p.width]);

// Absence of a diagnostic is insufficient. Require an unbounded proof for
// the same method on every target and preserve the other successful checks.
function verified(before, after, issue, edit) {
    if (!before.proofs?.includes(issue.proof) || !after.proofs?.length) return false;
    const remaining = new Map(after.proofs.map(p => [identity(p), p]));
    if (remaining.size !== after.proofs.length || after.proofs.length !== before.proofs.length) return false;
    for (const p of before.proofs) {
        const next = remaining.get(identity(p));
        if (!next || (p.ok && !next.ok) || (p.proved && !next.proved)) return false;
        if (p.method === issue.proof.method && p.assembly === issue.proof.assembly && !next.proved) return false;
        remaining.delete(identity(p));
    }
    return preservesIssues(before, after, issue.file, edit);
}

function preservesIssues(before, after, file, edit) {
    // A previously failing caller may now also violate the new precondition.
    // Apply changes bottom-up so their original coordinates remain valid.
    // A diagnostic inside replaced text has no reliable correspondence.
    const edits = Array.isArray(edit) ? [...edit].sort((a, b) => b.line - a.line) : edit ? [edit] : [];
    let baseline = [...before.issues];
    for (const change of edits) {
        const inserted = change.insert.split(/\r?\n/);
        baseline = baseline.map(old => {
            if (!old || old.file !== file || old.line < change.line) return old;
            const line = old.line + inserted.length - 1;
            if (old.line > change.line) return { ...old, line };
            if (old.column < change.column) return old;
            const end = change.endColumn ?? change.column;
            if (old.column < end) return undefined;
            const start = inserted.length === 1 ? change.column : 0;
            return { ...old, line, column: start + inserted.at(-1).length + old.column - end };
        });
    }
    return after.issues.every(d => {
        if (!d.proof) return false;
        const i = baseline.findIndex(old => old?.proof && identity(old.proof) === identity(d.proof) &&
            old.code === d.code && old.warning === d.warning && old.message === d.message &&
            old.file === d.file && old.line === d.line && old.column === d.column);
        if (i < 0) return false;
        baseline.splice(i, 1);
        return true;
    });
}

function quickFixes(vscode, context, results, settings, log, diagnostics) {
    const { workspace, languages, CodeActionKind } = vscode;
    let current;
    function reset() {
        current?.controller.abort();
        current = undefined;
    }
    async function provideCodeActions(doc, range, request, token) {
        if (request.only && !request.only.contains(CodeActionKind.QuickFix)) return [];
        // VS Code can omit the diagnostic when the cursor is in the expression
        // past the squiggle. Only look up current DotNetProve diagnostics.
        const diagnostic = diagnostics.get(doc.uri)?.find(d => d.code === 'PROVE001' &&
            (range.isEmpty ? d.range.start.line === range.start.line : d.range.intersection(range)) &&
            d.message.includes('breaks its Ensures'));
        if (token.isCancellationRequested || (!diagnostic && !settings().get('inferContracts'))) return [];
        const file = doc.uri.fsPath;
        const text = doc.getText();
        const matches = [];
        for (const [project, baseline] of results) {
            const issue = diagnostic && baseline.issues.find(i => i.file === file &&
                i.line === diagnostic.range.start.line && i.proof && i.message.includes('breaks its Ensures'));
            const oldEdit = issue && overflowEdit(text, issue);
            if (oldEdit) {
                matches.push({ project, baseline, issue, edit: oldEdit });
                continue;
            }
            if (!settings().get('inferContracts')) continue;
            for (const method of baseline.methods ?? []) {
                if (method.file !== file || !method.suggestions?.length) continue;
                const edit = inferenceEdit(text, method);
                if (!edit || ![edit.header, method.line].includes(range.start.line)) continue;
                const others = baseline.methods.filter(m => m.proof.method === method.proof.method &&
                    m.proof.assembly === method.proof.assembly);
                if (others[0] !== method || others.some(m => JSON.stringify(m.suggestions) !== JSON.stringify(method.suggestions))) continue;
                matches.push({ project, baseline, issue: method, edit });
            }
        }
        if (matches.length !== 1) return [];
        const [{ project, baseline, issue, edit }] = matches;
        const version = doc.version;
        if (current?.issue !== issue || current.doc !== doc || current.version !== version) {
            reset();
            const snapshots = new Map();
            for (const [name, expected] of baseline.versions) {
                const source = workspace.textDocuments.find(d => d.uri.fsPath === name);
                if (!source?.isDirty || source.version !== expected) return [];
                snapshots.set(name, source.getText());
            }
            if (doc.isDirty && !snapshots.has(file)) return [];
            snapshots.set(file, edit.text);
            const controller = new AbortController();
            const timer = setTimeout(() => controller.abort(), settings().get('projectTimeout') * 1000);
            // A private preview never writes the document, replaces diagnostics
            // or competes for the background worker's MSBuild session.
            const check = checkProject({
                project, snapshots, signal: controller.signal, timeout: settings().get('timeout'),
                fsharpPurity: settings().get('fsharpPurity'), inferContracts: settings().get('inferContracts'),
                extension: context.extensionPath, cache: context.storageUri.fsPath,
                restoreMissingAssets: false, proofCache: false, log: () => {}
            }).then(result => verified(baseline, result, issue, edit)).catch(error => {
                if (!controller.signal.aborted) log('Quick Fix verification failed — ' + error.message);
                return false;
            }).finally(() => clearTimeout(timer));
            current = { issue, doc, version, controller, check };
        }
        const pending = current;
        if (!await pending.check || token.isCancellationRequested || pending !== current ||
            doc.isClosed || doc.version !== version || results.get(project) !== baseline) return [];
        const action = new vscode.CodeAction(edit.title ?? 'Strengthen precondition with ' + edit.condition + ' (verified)', CodeActionKind.QuickFix);
        if (diagnostic) action.diagnostics = [diagnostic];
        action.edit = new vscode.WorkspaceEdit();
        if (edit.endColumn)
            action.edit.replace(doc.uri, new vscode.Range(edit.line, 0, edit.line, edit.endColumn), edit.insert);
        else action.edit.insert(doc.uri, new vscode.Position(edit.line, edit.column), edit.insert);
        return [action];
    }
    const provider = languages.registerCodeActionsProvider({ scheme: 'file', pattern: '**/*.{cs,fs}' },
        { provideCodeActions }, { providedCodeActionKinds: [CodeActionKind.QuickFix] });
    return { reset, dispose() { reset(); provider.dispose(); } };
}

module.exports = { overflowEdit, inferenceEdit, verified, preservesIssues, quickFixes };
