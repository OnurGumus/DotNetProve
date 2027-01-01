'use strict';

const { declaration } = require('./codeLens');
const { codeLines } = require('./folding');
const { proofKind } = require('./presentation');

const command = 'dotnetProve.generateUnquoteTest';
const suffixes = new Map([['Int32', ''], ['UInt32', 'u'], ['Int64', 'L'], ['UInt64', 'UL']]);

const listType = 'Microsoft.FSharp.Collections.FSharpList`1<';
const identifier = /^[A-Za-z_]\w*$/;
// Valid CLR names may be F# keywords. Quote each validated component.
const quoted = name => '``' + name + '``';

// Model text is for display only. Build code from typed values, rejecting
// malformed names, incomplete fields and decimals that would be rounded.
function listLiteral(node, expected, depth = 0) {
    if (!node || depth > 5 || typeof node.value !== 'string') return;
    const { kind, value, items, fields } = node;
    if (kind === 'null' && (!expected || expected === 'String' || expected === 'System.String'))
        return value === 'null' ? 'null' : undefined;
    if (expected && !['list', 'record', 'case'].includes(kind) &&
        kind !== expected && 'System.' + kind !== expected) return;
    if (kind === 'String') {
        if (value.length > 16) return;
        if (node.utf16 !== undefined) {
            // An F# string literal cannot preserve a lone surrogate.
            const units = node.utf16;
            if (!Array.isArray(units) || !units.length || units.length !== value.length ||
                !units.every(n => Number.isInteger(n) && n >= 0 && n <= 0xffff)) return;
            const chars = units.map(n => "'\\u" + n.toString(16).padStart(4, '0') + "'");
            return 'global.System.String([| ' + chars.join('; ') + ' |])';
        }
        return '"' + value.replace(/["\\\x00-\x1f\x7f-\uffff]/g, ch =>
            '\\u' + ch.charCodeAt(0).toString(16).padStart(4, '0')) + '"';
    }
    if (kind === 'Decimal') {
        if (!/^-?(?:0|[1-9]\d{0,28})(?:\.\d{1,28})?$/.test(value) ||
            BigInt(value.replace(/[-.]/g, '')) > (1n << 96n) - 1n) return;
        return value.startsWith('-') ? '(' + value + 'm)' : value + 'm';
    }
    if (kind === 'Boolean' || suffixes.has(kind)) return literal({ type: kind, value });
    if (!Array.isArray(items) || !value.split(/[./]/).every(part => identifier.test(part))) return;
    if (kind === 'list') {
        if (items.length > 8 || (expected && expected !== listType + value + '>')) return;
        const elements = items.map(item => listLiteral(item, value, depth + 1));
        if (!elements.includes(undefined)) return '[' + elements.join('; ') + ']';
        return;
    }
    const name = 'global.' + value.split(/[./]/).map(quoted).join('.');
    if (kind === 'case' && items.length === 1 && items[0]?.kind === 'Decimal' &&
        value.slice(0, value.lastIndexOf('/')) === expected) {
        const amount = listLiteral(items[0], 'Decimal', depth + 1);
        if (amount) return name + ' ' + amount;
    }
    if (kind !== 'record' || value !== expected || !Array.isArray(fields) ||
        !fields.length || fields.length !== items.length || new Set(fields).size !== fields.length ||
        !fields.every(field => typeof field === 'string' && identifier.test(field))) return;
    const values = items.map(item => listLiteral(item, undefined, depth + 1));
    if (values.includes(undefined)) return;
    return '({ ' + fields.map((f, i) => quoted(f) + ' = ' + values[i]).join('; ') + ' } : ' + name + ')';
}

function literal({ type, value, tree }) {
    if (typeof type !== 'string') return;
    if (tree?.kind === 'record') return listLiteral(tree, type);
    if (tree?.kind === 'case') {
        const expr = listLiteral(tree, type);
        return expr && '(' + expr + ')';
    }
    if (type.startsWith(listType)) return tree?.kind === 'list' ? listLiteral(tree, type) : undefined;
    if (typeof value !== 'string') return;
    if (type === 'Boolean') return /^(true|false)$/.test(value) ? value : undefined;
    if (!suffixes.has(type) || !/^-?(?:0|[1-9]\d{0,19})$/.test(value)) return;
    const bits = type.endsWith('64') ? 64 : 32;
    const n = BigInt(value);
    if ((type.startsWith('U') ? BigInt.asUintN(bits, n) : BigInt.asIntN(bits, n)) !== n) return;
    const text = value + suffixes.get(type);
    return n < 0n ? '(' + text + ')' : text;
}

// A module can have a different CLR name (for example, ModuleSuffix).
// Accept a simple, explicit module declaration only when both names agree.
function sourceModule(code, start) {
    let owner;
    for (let i = start - 1; i >= 0; i--) {
        if (/^namespace\b/.test(code[i])) {
            const ns = /^namespace\s+([\w.]+)$/.exec(code[i]);
            return ns && owner ? ns[1] + '.' + owner : undefined;
        }
        // A namespace can contain earlier sibling modules. Use the nearest
        // declaration and let the compiled signature confirm its full name.
        if (owner || !/^module\b/.test(code[i])) continue;
        const match = /^module\s+([\w.]+)\s*(=)?$/.exec(code[i]);
        if (!match) return;
        if (!match[2]) return match[1];
        owner = match[1];
    }
    return owner;
}

// Use the original Boolean spec as the assertion. Reconstructing a policy
// from the implementation or asserting the buggy return value would be wrong.
function testCall(header, method, explanation, owner) {
    const args = explanation.arguments;
    if (!explanation.testableSpec || !args?.length || method.proof.ok !== false ||
        proofKind(method.proof, method.result) !== 'failed' ||
        !method.target || (method.target.startsWith('Zero ') && method.target !== 'Zero dotnet')) return;
    const fn = /^let\s+(?:rec\s+)?([A-Za-z_]\w*)\s*(.*?)\s*(?::\s*bool\s*)?=/.exec(header);
    if (!fn || fn[1] !== method.name) return;
    if (!owner || !/^[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*$/.test(owner) ||
        method.proof.method !== owner + '::' + method.name + '(' + args.map(a => a.type).join(',') + ')Boolean') return;

    // CLI signatures flatten F# argument groups. Accept only simple bindings
    // whose names agree with metadata, never guess tupled versus curried calls.
    const tuple = fn[2].includes(',');
    if (tuple && !/^\([^()]+\)$/.test(fn[2])) return;
    const parameters = tuple ? fn[2].slice(1, -1).split(',').map(s => s.trim()) :
        fn[2].replace(/\s*\(\s*(\w+)(?:\s*:\s*[\w.]+(?:\s+list)?)?\s*\)/g, ' $1 ').trim().split(/\s+/);
    if (parameters.length !== args.length || parameters.some((p, i) =>
        /^(\w+)(?:\s*:\s*[\w.]+(?:\s+list)?)?$/.exec(p)?.[1] !== args[i].name)) return;
    const values = args.map(literal);
    if (values.includes(undefined)) return;
    return 'global.' + owner + '.' + method.name + ' ' +
        (tuple ? '(' + values.join(', ') + ')' : values.join(' '));
}

function candidates(doc, results, line) {
    const file = doc.uri.fsPath;
    if (!/\.fs$/i.test(file)) return [];
    let code;
    const choices = [];
    for (const [project, result] of results) {
        if (!result.versions || result.versions.get(file) !== (doc.isDirty ? doc.version : undefined)) continue;
        for (const method of result.methods ?? []) {
            if (method.file !== file || !method.explanations?.length) continue;
            code ??= codeLines(doc.getText(), true);
            const start = declaration(code, method, true);
            if (start === undefined || (line !== start && line !== method.line)) continue;
            const owner = sourceModule(code, start);
            for (const explanation of method.explanations) {
                const call = testCall(code[start], method, explanation, owner);
                if (call) choices.push({ project, method, call });
            }
        }
    }
    return choices;
}

function unquoteActions(vscode, results) {
    const { commands, languages, CodeActionKind, workspace, window } = vscode;
    const kind = CodeActionKind.QuickFix;
    return [
        languages.registerCodeActionsProvider({ scheme: 'file', pattern: '**/*.fs' }, {
            provideCodeActions(doc, range, request, token) {
                if (token.isCancellationRequested || (request.only && !request.only.contains(kind))) return [];
                const line = range.start.line;
                return candidates(doc, results, line).map(({ project, method, call }) => {
                    const title = 'Generate Unquote regression test · ' + call.slice('global.'.length) + ' · ' + method.target;
                    const action = new vscode.CodeAction(title, kind);
                    action.command = { command, title, arguments: [doc.uri, doc.version, line, project, method.proof.run, call] };
                    return action;
                });
            }
        }, { providedCodeActionKinds: [kind] }),
        commands.registerCommand(command, async (uri, version, line, project, run, call) => {
            const doc = workspace.textDocuments.find(d => d.uri.scheme === 'file' &&
                d.uri.fsPath === uri.fsPath && d.version === version);
            if (!doc) return;
            const choice = candidates(doc, results, line).find(c =>
                c.project === project && c.method.proof.run === run && c.call === call);
            if (!choice) return;
            const content = [
                'module ' + choice.method.name + 'RegressionTests', '',
                'open Swensen.Unquote', '',
                '[<Xunit.Fact>]', 'let ``' + choice.method.name + ' holds for the counterexample`` () =',
                '    test <@ ' + choice.call + ' @>', ''
            ].join('\n');
            const draft = await workspace.openTextDocument({ language: 'fsharp', content });
            await window.showTextDocument(draft);
        })
    ];
}

module.exports = { unquoteActions, testCall, sourceModule };
