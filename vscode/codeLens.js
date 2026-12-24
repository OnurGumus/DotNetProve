'use strict';

const { explain } = require('./counterexamples');
const { codeLines } = require('./folding');
const { proofKind, describeIssue } = require('./presentation');

const command = 'dotnetProve.showMethodProof';
const labels = {
    failed: '✗ Failed', errors: 'Check error', skipped: 'Skipped', undecided: 'Undecided',
    bounded: 'Bounded', conditional: 'Conditional', expected: 'Expected outcome', proved: '✓ Proven'
};
const priority = Object.keys(labels);

// A completed local function can lie between the method signature and
// both the cursor and the first sequence point. Only accept a declaration
// whose body actually contains the requested line.
function csharpScope(code, line) {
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
        if (line <= end) return { kind: 'method', name: match[1], start: i, end };
    }
}

// A Release PDB generally points at the first statement. Look back from that
// exact sequence point, so overloads and identically named members stay apart.
function declaration(lines, method, fsharp) {
    let { name, line } = method;
    if (line < 0 || line >= lines.length) return;
    if (name === '.ctor') name = method.proof.method.split('::')[0].split(/[./]/).at(-1).split('`')[0];
    if (!/^[\p{L}_][\p{L}\p{N}_']*$/u.test(name)) return;
    const id = name.replace(/^(get|set)_/, '');
    const member = fsharp
        ? new RegExp(`(?:\\b(?:let|and|member|override)\\s+(?:(?:private|internal|inline|rec|mutable)\\s+)*|\\.)${id}(?![\\w'])`)
        : new RegExp(`(?:^|[\\s@])${id}\\s*` + (id !== name ? '(?:[{=]|$)' : '(?:<[^()]*>\\s*)?\\('));
    for (let i = line; i >= 0; i--) {
        const code = lines[i];
        if (!code) continue;
        if (!fsharp && i < line && /[;}]$/.test(code)) break;
        if (member.test(code) && !/^(?:return|throw|if|while)\b/.test(code)) return i;
        // The first F# sequence point may be a local binding. Only cross
        // that binding when the preceding line opens the requested body.
        if (fsharp && i === line && /^let\s/.test(code) && i > 0
            && /^(?:let|and|(?:static\s+)?member|override)\s.*=$/.test(lines[i - 1])
            && member.test(lines[i - 1])) return i - 1;
        if (fsharp && /^(?:let|member|override|type|module|and)\b/.test(code)) break;
        if (!fsharp && i < line && /\{/.test(code) && !/^(?:unsafe\s*)?\{$/.test(code)) break;
    }
    if (!fsharp) {
        const scope = csharpScope(lines, line);
        if (scope?.name === name) return scope.start;
    }
}

const time = ms => ms === 0 ? '<1 ms' : ms + ' ms';
const compact = s => s.length > 55 ? s.slice(0, 54) + '…' : s;

// Older editor reports only carry the assumption in the display text.
// Separate signatures at ", " (parameter lists use commas without spaces).
function opaqueNames(group) {
    const names = new Set();
    for (const { result, proof } of group) {
        const signatures = proof.opaqueAssumptions ??
            /\(conditional on pure, total, deterministic (.+?)\)(?= \(|$)/.exec(result)?.[1].split(', ');
        for (const signature of signatures ?? []) {
            const name = /::([^()]+)\(/.exec(signature)?.[1];
            if (name) names.add(name);
        }
    }
    return [...names].sort();
}

function summary(group, showInputs) {
    const first = group[0];
    const kind = proofKind(first.proof, first.result);
    let title = labels[kind];
    if (kind === 'proved') title += ' · ' + time(group.reduce((sum, m) => sum + m.ms, 0));
    if (kind === 'conditional' || kind === 'bounded') {
        const helpers = opaqueNames(group);
        if (helpers.length) title += ' · assumes ' + compact(helpers.join(', '));
    }
    if (kind === 'bounded') {
        const limits = group.map(m => /^proved for spans up to (\d+)/.exec(m.result)).filter(Boolean);
        if (limits.length) title += ' · spans up to ' + Math.min(...limits.map(match => Number(match[1])));
    }
    if (kind === 'failed' && showInputs) {
        const { witness } = describeIssue({ code: 'PROVE001',
            message: first.name + ' (nint ' + first.proof.width + '): ' + first.result.split('\n')[0] });
        if (witness) title += ' · ' + compact(witness.replace(/(-?\d+) \(0x[0-9a-f]+\)/gi, '$1'));
    }
    if (kind === 'skipped') title += ' · ' + compact(first.result.slice('skipped: '.length));
    if (kind === 'undecided') title += first.result.startsWith('relies on ') ? ' · unproved dependency' : ' · solver returned unknown';
    if (group.some(m => m.suggestions?.length)) title += ' · Suggested contracts';
    if (group.length > 1) title += ' · ' + group.length + ' checks';
    return title;
}

function methodGroups(text, fsharp, methods, showInputs = true) {
    const lines = codeLines(text, fsharp);
    let source;
    const groups = new Map();
    for (const method of methods) {
        const line = declaration(lines, method, fsharp);
        if (line === undefined) continue;
        if (!groups.has(line)) groups.set(line, []);
        groups.get(line).push(method);
    }
    const rank = m => priority.indexOf(proofKind(m.proof, m.result));
    return [...groups].map(([line, group]) => {
        group.sort((a, b) => rank(a) - rank(b));
        const heading = m => [
            m.proof.method,
            [m.project, m.target, 'nint ' + m.proof.width, time(m.ms)].filter(Boolean).join(' · ')
        ].join('\n');
        const report = m => m.suggestions?.length
            ? [m.result, 'Verified contract suggestion', ...m.suggestions].join('\n') : m.result;
        const tooltip = group.map(m => heading(m) + '\n' + report(m)).join('\n\n');
        const hasPath = group.some(m => m.explanations?.length);
        const details = !hasPath ? tooltip : group.map(m => {
            const paths = (m.explanations ?? []).map(e =>
                explain(e, source ??= text.split(/\r?\n/), fsharp, lines, line, m.name));
            return [heading(m), ...paths, report(m)].join('\n\n');
        }).join('\n\n');
        return { line, title: summary(group, showInputs), details,
            tooltip: (hasPath ? 'Explain failure' : 'Show proof details') + '\n' + tooltip };
    });
}

function proofLenses(vscode, results) {
    const { workspace, commands, languages, window } = vscode;
    const refresh = new vscode.EventEmitter();
    let cached = new WeakMap();
    let output;

    function groups(doc) {
        const config = workspace.getConfiguration('dotnetProve', doc.uri);
        if (!config.get('codeLens')) return [];
        const hit = cached.get(doc);
        if (hit?.version === doc.version && hit.dirty === doc.isDirty) return hit.groups;
        const file = doc.uri.fsPath;
        const methods = [];
        for (const [project, result] of results) {
            if (!result.methods || result.versions.get(file) !== (doc.isDirty ? doc.version : undefined)) continue;
            for (const m of result.methods) {
                if (m.file === file) methods.push({ ...m, project: workspace.asRelativePath(project) });
            }
        }
        const groups = methods.length ? methodGroups(doc.getText(), /\.fs$/i.test(file), methods,
            config.get('inlineCounterexamples')) : [];
        cached.set(doc, { version: doc.version, dirty: doc.isDirty, groups });
        return groups;
    }

    const provider = languages.registerCodeLensProvider({ scheme: 'file', pattern: '**/*.{cs,fs}' }, {
        onDidChangeCodeLenses: refresh.event,
        provideCodeLenses(doc) {
            return groups(doc).map(({ line, title, tooltip }) => new vscode.CodeLens(
                new vscode.Range(line, 0, line, 0), {
                    command, title, tooltip: 'DotNetProve · ' + tooltip,
                    arguments: [doc.uri.fsPath, doc.version, line]
                }));
        }
    });
    const show = commands.registerCommand(command, (file, version, line) => {
        const doc = workspace.textDocuments.find(d => d.uri.fsPath === file && d.version === version);
        const entry = doc && groups(doc).find(g => g.line === line);
        if (!entry) return;
        output ??= window.createOutputChannel('DotNetProve — Method');
        output.replace(entry.details + '\n');
        output.show(true);
    });
    return {
        update() { cached = new WeakMap(); refresh.fire(); },
        dispose() { provider.dispose(); show.dispose(); refresh.dispose(); output?.dispose(); }
    };
}

module.exports = { proofLenses, methodGroups, labels, declaration, csharpScope };
