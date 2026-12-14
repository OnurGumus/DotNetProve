'use strict';

const { codeLines } = require('./folding');
const { inferenceEdit } = require('./quickFix');

const command = 'dotnetProve.suggestContracts';

// Standalone declarations also work in a plain VS Code installation without
// a language server. The result is only a search window. The actual edit
// must resolve back to this declaration from the compiler's sequence point.
function scopes(text, file, line) {
    const fs = /\.fs$/i.test(file);
    const raw = text.split(/\r?\n/);
    const code = codeLines(text, fs);
    const indent = i => raw[i].match(/^\s*/)[0].length;
    const result = [];
    if (fs) {
        // The nearest enclosing module and the outer function containing
        // any local bindings. File-level modules have no indentation block.
        let level = Infinity;
        let member;
        for (let i = line; i >= 0; i--) {
            if (!code[i]) continue;
            if (/^namespace\b/.test(code[i])) break;
            if (indent(i) >= level && !/^module\b/.test(code[i])) continue;
            const module = /^module\s+(?:(?:private|internal|rec)\s+)*([\w.']+)\s*(=)?$/.exec(code[i]);
            const fn = /^(?:let\s+(?:(?:private|internal|inline|rec)\s+)*|(?:static\s+)?member\s+(?:\w+\.)?)(\w+)\b[^=]*=/.exec(code[i]);
            if (module || fn) {
                let end = i;
                while (end + 1 < code.length && (!code[end + 1] || indent(end + 1) > indent(i) ||
                    (module && !module[2] && !/^namespace\b/.test(code[end + 1])))) end++;
                if (line <= end) {
                    if (module) {
                        result.push({ kind: 'module', name: module[1], start: i, end });
                        break;
                    }
                    member = { kind: /^(?:static )?member\b/.test(code[i]) ? 'method' : 'function', name: fn[1], start: i, end };
                }
            }
            level = Math.min(level, indent(i));
        }
        if (member) result.unshift(member);
    } else {
        for (let i = line; i >= 0; i--) {
            const match = /^(?:(?:public|private|internal|protected|static|sealed|override|virtual|new|unsafe|readonly)\s+)*[\w.<>?,\[\]]+\s+(\w+)\s*\([^()]*\)\s*(.*)$/.exec(code[i]);
            if (!match || /^(?:return|throw|yield|await|new)\b/.test(code[i])) continue;
            let end = i, tail = match[2];
            while (!tail && end + 1 < code.length) tail = code[++end];
            if (/^=>/.test(tail)) {
                while (!tail.includes(';') && end + 1 < code.length) tail = code[++end];
                if (!/;$/.test(tail)) continue;
            } else if (tail.startsWith('{')) {
                let depth = 0;
                do {
                    for (const ch of tail) depth += ch === '{' ? 1 : ch === '}' ? -1 : 0;
                    if (!depth || end + 1 === code.length) break;
                    tail = code[++end];
                } while (depth > 0);
                if (depth) continue;
            } else continue;
            if (line <= end) result.push({ kind: 'method', name: match[1], start: i, end });
            break;
        }
    }
    result.push({ kind: 'file', start: 0, end: code.length - 1 });
    return result;
}

function contractActions(vscode, source, run) {
    const { CodeActionKind, languages, commands, workspace } = vscode;
    const kinds = [CodeActionKind.RefactorRewrite, CodeActionKind.QuickFix];
    const selector = { scheme: 'file', pattern: '**/*.{cs,fs}' };
    return [
        languages.registerCodeActionsProvider(selector, {
            provideCodeActions(doc, range, request, token) {
                // The normal lightbulb lists each action once. Also support
                // keybindings explicitly restricted to Quick Fixes.
                const kind = kinds.find(k => !request.only || request.only.contains(k));
                if (!kind || token.isCancellationRequested || !source(doc.uri)) return [];
                const line = range.start.line;
                return scopes(doc.getText(), doc.uri.fsPath, line).map(scope => {
                    const title = 'Suggest contracts for this ' + scope.kind + (scope.name ? ' · ' + scope.name : '');
                    const action = new vscode.CodeAction(title, kind);
                    action.command = { command, title, arguments: [doc.uri, doc.version, line, scope.kind] };
                    return action;
                });
            }
        }, { providedCodeActionKinds: kinds }),
        commands.registerCommand(command, (uri, version, line, kind) => {
            const doc = workspace.textDocuments.find(d => d.uri.scheme === 'file' && d.uri.fsPath === uri.fsPath && d.version === version);
            if (!doc || !source(doc.uri)) return;
            const scope = scopes(doc.getText(), doc.uri.fsPath, line).find(s => s.kind === kind);
            if (scope) return run({ ...scope, doc, version, file: doc.uri.fsPath });
        })
    ];
}

// Combine attributes at a declaration with a possible expression-to-block
// replacement. All coordinates refer to the original document snapshot.
function combine(text, entries) {
    const changes = new Map();
    const clauses = new Map();
    const edits = [];
    for (const { item, edit, choice } of entries) {
        if (choice[0].startsWith('[')) edits.push({ item, edit });
        else {
            if (!clauses.has(item)) clauses.set(item, []);
            clauses.get(item).push(...choice);
        }
    }
    for (const [item, suggestions] of clauses) {
        const edit = inferenceEdit(text, { ...item, suggestions });
        if (!edit) return;
        edits.push({ item, edit });
    }
    for (const { item, edit } of edits) {
        let change = changes.get(edit.line);
        if (!change) {
            change = { item, line: edit.line, column: 0, insert: '', endColumn: 0 };
            changes.set(edit.line, change);
        }
        if (change.item !== item || (change.endColumn && edit.endColumn)) return;
        if (edit.endColumn) {
            change.endColumn = edit.endColumn;
            change.insert += edit.insert;
        } else change.insert = edit.insert + change.insert;
    }
    const lines = text.split('\n');
    for (const { line, insert, endColumn } of changes.values())
        lines[line] = insert + lines[line].slice(endColumn);
    return { changes: [...changes.values()], text: lines.join('\n') };
}

module.exports = { scopes, contractActions, combine };
