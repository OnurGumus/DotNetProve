'use strict';

const { declaration } = require('./codeLens');
const { codeLines } = require('./folding');
const { proofKind } = require('./presentation');

const command = 'dotnetProve.generateUnquoteTest';
const suffixes = new Map([['Int32', ''], ['UInt32', 'u'], ['Int64', 'L'], ['UInt64', 'UL']]);

function literal({ type, value }) {
    if (typeof value !== 'string') return;
    if (type === 'Boolean') return /^(true|false)$/.test(value) ? value : undefined;
    if (!suffixes.has(type) || !/^-?(?:0|[1-9]\d{0,19})$/.test(value)) return;
    const bits = type.endsWith('64') ? 64 : 32;
    const n = BigInt(value);
    if ((type.startsWith('U') ? BigInt.asUintN(bits, n) : BigInt.asIntN(bits, n)) !== n) return;
    const text = value + suffixes.get(type);
    return n < 0n ? '(' + text + ')' : text;
}

// Use the original Boolean spec as the assertion. Reconstructing a policy
// from the implementation or asserting the buggy return value would be wrong.
function testCall(header, method, explanation) {
    const args = explanation.arguments;
    if (!explanation.testableSpec || !args?.length || method.proof.ok !== false ||
        proofKind(method.proof.ok, method.result) !== 'failed' ||
        !method.target || (method.target.startsWith('Zero ') && method.target !== 'Zero dotnet')) return;
    const fn = /^let\s+(?:rec\s+)?([A-Za-z_]\w*)\s*(.*?)\s*(?::\s*bool\s*)?=/.exec(header);
    if (!fn || fn[1] !== method.name) return;
    const owner = method.proof.method.split('::')[0];
    if (!/^[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*$/.test(owner) ||
        method.proof.method !== owner + '::' + method.name + '(' + args.map(a => a.type).join(',') + ')Boolean') return;

    // CLI signatures flatten F# argument groups. Accept only simple bindings
    // whose names agree with metadata, never guess tupled versus curried calls.
    const tuple = fn[2].includes(',');
    if (tuple && !/^\([^()]+\)$/.test(fn[2])) return;
    const parameters = tuple ? fn[2].slice(1, -1).split(',').map(s => s.trim()) :
        fn[2].replace(/\s*\(\s*(\w+)(?:\s*:\s*\w+)?\s*\)/g, ' $1 ').trim().split(/\s+/);
    if (parameters.length !== args.length || parameters.some((p, i) =>
        /^(\w+)(?:\s*:\s*\w+)?$/.exec(p)?.[1] !== args[i].name)) return;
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
            for (const explanation of method.explanations) {
                const call = testCall(code[start], method, explanation);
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

module.exports = { unquoteActions, testCall };
