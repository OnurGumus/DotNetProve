'use strict';

const fs = require('node:fs/promises');
const { describeIssue, proofKind } = require('./presentation');

const { labels } = require('./codeLens');

// A portable PDB gives the statement, sometimes spanning several lines.
// Narrow it to one unambiguous call only. Never bind by a workspace-wide
// name search, or guess which of two calls in a single expression failed.
function span(lines, at) {
    const { line, column, endLine, endColumn } = at;
    if (!lines || line < 1 || endLine < line || endLine - line > 40 || endLine > lines.length ||
        column < 1 || column > lines[line - 1].length + 1 || endColumn < 1 || endColumn > lines[endLine - 1].length + 1) return;
    const parts = lines.slice(line - 1, endLine);
    parts[parts.length - 1] = parts.at(-1).slice(0, endColumn - 1);
    parts[0] = parts[0].slice(column - 1);
    return parts.join('\n');
}

function locate(text, at, name, single) {
    if (!text || !/^[\p{L}_][\p{L}\p{N}_']*$/u.test(name)) return;
    const fsharp = /\.fs$/i.test(at.file);
    const token = new RegExp("(?<![\\p{L}\\p{N}_'])" + name + "(?![\\p{L}\\p{N}_'])", 'gu');
    const [hit, other] = text.matchAll(token);
    if (!hit || other) return;
    const suffix = text.slice(hit.index + name.length);
    if (!fsharp && !/^\s*(?:<[^()]*>\s*)?\(/.test(suffix)) return;
    const prefix = text.slice(0, hit.index).split('\n');
    const line = at.line + prefix.length - 2;
    const column = prefix.at(-1).length + (prefix.length === 1 ? at.column - 1 : 0);
    const method = { line, column, length: name.length };
    let argument;
    if (single) {
        // Only highlight a whole, simple argument. For compound expressions,
        // named arguments and multiple parameters, point at the method.
        const match = /^[ \t]*\([ \t]*(-?\d+[uUlL]*|[\p{L}_][\p{L}\p{N}_']*)[ \t]*\)/u.exec(suffix)
            ?? (fsharp && /^[ \t]+(-?\d+[uUlL]*|[\p{L}_][\p{L}\p{N}_']*)[ \t]*$/u.exec(suffix));
        if (match) argument = { line, column: column + name.length + suffix.indexOf(match[1]), length: match[1].length };
    }
    return { method, argument };
}

function key(proof, caller, pc) {
    return JSON.stringify([proof.run, proof.width, caller, pc]);
}

function signature(key, names) {
    const [head, types, result] = key.replace('::', '.').split(/[()]/);
    const args = types.split(',');
    const parameters = names.length === args.length && !types.includes('<')
        ? args.map((t, i) => names[i] ? names[i] + ': ' + t : t).join(', ') : types;
    return head + '(' + parameters + ') → ' + result;
}

// Build once per completed check. Only read actual Compile inputs, never
// arbitrary paths from a PDB. Unsaved text takes precedence over disk.
async function indexContracts(result, snapshots, signal) {
    const { inputs, issues, bindings } = result;
    const calls = new Map();
    if (!bindings.length) return calls;
    const files = new Map();
    for (const { conditions, locations } of bindings) {
        for (const { at: { file } } of [...conditions, ...locations]) {
            if (inputs.has(file) && /\.[cf]s$/i.test(file)) files.set(file, null);
        }
    }
    const names = [...files.keys()];
    for (let i = 0; i < names.length; i += 8) {
        signal.throwIfAborted();
        await Promise.all(names.slice(i, i + 8).map(async file => {
            try {
                const text = snapshots?.get(file) ?? await fs.readFile(file, 'utf8');
                files.set(file, text.replace(/^\uFEFF/, '').split(/\r?\n/));
            } catch { /* Keep ordinary diagnostics if a source disappeared. */ }
        }));
    }
    const failed = new Map();
    for (const issue of issues) {
        if (!issue.requirement || issue.warning || !issue.proof) continue;
        const id = key(issue.proof, issue.requirement.caller, issue.requirement.pc);
        if (!failed.has(id)) failed.set(id, []);
        failed.get(id).push(issue);
    }
    for (const { proof, name, target, result: outcome, parameters, conditions, locations } of bindings) {
        const clauses = [];
        for (const { kind, at, pc } of conditions) {
            const raw = span(files.get(at.file), at);
            if (!raw) continue;
            const match = /^(?:(?:global(?:::|\.))?System\.Diagnostics\.Contracts\.)?Contract\s*\.\s*(Requires|Ensures)\s*(?:<[^()]+>)?\s*\(([\s\S]*)\);?\s*$/.exec(raw.trim());
            if (match && match[1] === kind && match[2].length <= 2048)
                clauses.push({ kind, expression: match[2].trim(), pc, file: at.file, line: at.line - 1, column: at.column - 1 });
        }
        if (!clauses.length) continue;
        const callee = { signature: signature(proof.method, parameters), target, width: proof.width, clauses,
            status: labels[proofKind(proof.ok, outcome)] };
        for (const { at, caller, pc } of locations) {
            const position = locate(span(files.get(at.file), at), at, name, parameters.length === 1);
            if (!position) continue;
            const warnings = [];
            for (const issue of failed.get(key(proof, caller, pc)) ?? []) {
                const req = issue.requirement;
                if (issue.file !== at.file || req.assembly !== proof.assembly || req.method !== proof.method) continue;
                const clause = clauses.find(c => c.pc === req.clause && c.kind === 'Requires');
                if (!clause) continue;
                const { witness } = describeIssue(issue);
                const message = 'Call to ' + callee.signature.split('(')[0] + ' violates Contract.Requires(' +
                    clause.expression + ')' + (witness ? ' when ' + witness : '');
                issue.violation = { message, clause, range: position.argument ?? position.method };
                warnings.push(message);
            }
            const { line, column, length } = position.method;
            if (!calls.has(at.file)) calls.set(at.file, new Map());
            const byLine = calls.get(at.file);
            if (!byLine.has(line)) byLine.set(line, []);
            byLine.get(line).push({ column, length, callee, warnings });
        }
    }
    return calls;
}

function contractHovers(vscode, results) {
    const { languages, workspace, Hover, Range, MarkdownString } = vscode;
    return languages.registerHoverProvider({ scheme: 'file', pattern: '**/*.{cs,fs}' }, {
        provideHover(doc, pos, token) {
            if (token.isCancellationRequested || !workspace.getConfiguration('dotnetProve', doc.uri).get('contractHover')) return;
            const file = doc.uri.fsPath;
            const blocks = [], seen = new Set();
            let range;
            for (const [project, result] of results) {
                const sites = result.calls?.get(file)?.get(pos.line);
                if (!sites || result.versions.get(file) !== (doc.isDirty ? doc.version : undefined)) continue;
                for (const { column, length, callee, warnings } of sites) {
                    if (pos.character < column || pos.character >= column + length) continue;
                    const { signature, status, target, width, clauses } = callee;
                    if (workspace.textDocuments.some(d => d.isDirty && result.versions.get(d.uri.fsPath) !== d.version &&
                        clauses.some(c => c.file === d.uri.fsPath))) continue;
                    const id = JSON.stringify([project, signature, target, width, status, warnings, clauses]);
                    if (seen.has(id)) continue;
                    seen.add(id);
                    const block = new MarkdownString();
                    block.appendMarkdown('**DotNetProve** · ').appendText(signature);
                    block.appendMarkdown('\n\n').appendText('Callee · ' + status + ' · ' +
                        [workspace.asRelativePath(project), target, 'nint ' + width].filter(Boolean).join(' · '));
                    for (const { kind, expression } of clauses)
                        block.appendMarkdown('\n\n**' + kind + '**  ').appendText(expression);
                    for (const message of warnings) block.appendMarkdown('\n\n**✗** ').appendText(message);
                    blocks.push(block);
                    range = new Range(pos.line, column, pos.line, column + length);
                }
            }
            if (blocks.length) return new Hover(blocks, range);
        }
    });
}

module.exports = { contractHovers, indexContracts, locate };
