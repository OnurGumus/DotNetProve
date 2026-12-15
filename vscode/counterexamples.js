'use strict';

// One-based portable PDB coordinates. The end column is exclusive.
function span(lines, at) {
    const { line, column, endLine, endColumn } = at;
    if (![line, column, endLine, endColumn].every(Number.isInteger) ||
        !lines || line < 1 || endLine < line || (line === endLine && endColumn <= column) ||
        endLine - line > 40 || endLine > lines.length ||
        column < 1 || column > lines[line - 1].length + 1 || endColumn < 1 || endColumn > lines[endLine - 1].length + 1) return;
    const parts = lines.slice(line - 1, endLine);
    parts[parts.length - 1] = parts.at(-1).slice(0, endColumn - 1);
    parts[0] = parts[0].slice(column - 1);
    return parts.join('\n');
}

const operand = value => value.startsWith('-') ? '(' + value + ')' : value;
const contract = /^(?:(?:global(?:::|\.))?System\.Diagnostics\.Contracts\.)?Contract\.(Requires|Ensures|Assert)\s*\((.*)\);?$/;
const resultCall = /\bContract\.Result<(?:int|uint|long|ulong|bool|int64|uint32|uint64)>\(\)/g;

// Substitute only simple scalar expressions. Never run the user's code or
// compute intermediate results in JS (especially overflow and 64-bit math).
function substitute(expression, values, result, fsharp) {
    if (result !== undefined) expression = expression.replace(resultCall, result);
    if (!/^[\w\s()+*/%<>=!&|,\-]+$/.test(expression) ||
        /\/\/|\/\*|\(\*|\+\+|--|<-|->|=>|\b(?:let|fun|new|out|ref|is|as|var|nameof)\b/.test(expression) ||
        (!fsharp && /(?<![<>=!])=(?!=)/.test(expression))) return;
    return expression.replace(/\b[A-Za-z_]\w*\b/g, name => values.get(name) ?? name);
}

function expressionOf(text, fsharp) {
    const match = contract.exec(text);
    if (match) return match[2];
    if (fsharp) return text.replace(/^let\s+(?:mutable\s+)?\w+\s*=\s*/, '');
    return text.replace(/;$/, '').replace(/^(?:return\s+|(?:int|uint|long|ulong|bool|var)\s+\w+\s*=\s*)/, '');
}

// Optimizations can erase a second binding or a write. A name alone then
// cannot tell us which value belongs in the expression. Keep the IL steps.
function ambiguousNames(code, start, end, args, fsharp, methodName) {
    const declared = new Set(args.map(a => a.name));
    const omit = new Set();
    function bind(name) {
        if (declared.has(name)) omit.add(name);
        declared.add(name);
    }
    const body = code.slice(start, end);
    // Reference aliases and address-taking can change a value without a
    // visible store to its name. A deconstruction can write several names.
    const text = body.join(' ');
    if (/(?<!&)&(?!&)|\b(?:ref|out)\b/.test(text)) return null;
    if (!fsharp) {
        if (/\)\s*=(?!=|>)/.test(text)) return null;
        for (const [, name] of text.matchAll(/\b(\w+)\s*=(?!=|>)/g)) bind(name);
        for (const [, name] of text.matchAll(/\b(\w+)\s*(?:\+\+|--|(?:[+*/%&|^-]|<<|>>>?)=)/g)) omit.add(name);
        for (const [, name] of text.matchAll(/(?:\+\+|--)\s*(\w+)/g)) omit.add(name);
    } else {
        for (const [i, line] of body.entries()) {
            // Without a scope tree, a pattern can rebind any input or local.
            // Keep the expressions and IL steps, but omit the Values rows.
            if (/\b(?:match|function|fun|for|use|and|as|with)\b|->/.test(line)) return null;
            for (const match of line.matchAll(/\blet\b/g)) {
                const rest = line.slice(match.index + 3);
                const simple = /^\s+(?:mutable\s+)?(\w+)\s*(?::\s*\w+\s*)?=/.exec(rest);
                if (simple) bind(simple[1]);
                else if (i !== 0 || match.index !== 0 || !methodName ||
                    /^\s+(?:(?:private|internal|rec|inline)\s+)*([\w']+)/.exec(rest)?.[1] !== methodName) return null;
            }
            for (const [, name] of line.matchAll(/\b(\w+)\s*<-/g)) omit.add(name);
        }
    }
    return omit;
}

// A sequence point identifies a source region, not necessarily a single
// operation. Show it once above the actual steps selected by the model.
function explain({ input, steps, arguments: args }, lines, fsharp, code = lines, start = 0, methodName) {
    const rows = ['Counterexample · symbolic path'];
    const row = (kind, line, text) => rows.push('  ' + kind.padEnd(11) +
        (line ? 'L' + line : '').padEnd(7) + text);
    if (input) row('Input', null, input.replace(/(-?\d+) \(0x[0-9a-f]+\)/gi, '$1'));
    const end = Math.max(...steps.map(s => s.endLine ?? 0));
    const omit = ambiguousNames(code, start, end, args ?? [], fsharp, methodName);
    const values = new Map();
    for (const a of args ?? []) if (omit && !omit.has(a.name)) values.set(a.name, operand(a.value));
    let previous, result;
    for (const step of steps) {
        const { kind, line, detail } = step;
        const raw = span(lines, step)?.trim();
        const source = raw && raw.length <= 512 ? raw.replace(/\s*\n\s*/g, ' ') : undefined;
        const clause = contract.exec(source ?? lines[line - 1]?.trim() ?? '');
        const key = source && [line, step.column, step.endLine, step.endColumn].join('/');
        // Optimized returns may be attributed to the last visible statement
        // on another branch. Only show a return by itself for an explicit return.
        if (source && key !== previous && (['Evaluate', 'Compare', 'Local', 'Branch', 'Assert', 'Ensures'].includes(kind) ||
            (kind === 'Return' && /^return\s/.test(source)))) {
            const expression = expressionOf(source, fsharp);
            row('Expression', line, expression);
            const applied = omit && substitute(expression, values, result, fsharp);
            if (applied && applied !== expression) row('Values', null, applied);
        }
        let text = detail;
        if (clause && clause[1] === kind && !clause[2].includes(';')) {
            text = clause[2] + (kind === 'Requires' ? '  ✓ assumed' : '  ✗ false');
        } else if (kind === 'Branch' && !source && lines[line - 1]) {
            text = lines[line - 1].trim() + '  ' + detail;
        } else if (kind === 'Failure' || kind === 'Ensures' || kind === 'Assert') {
            text = '✗ ' + detail;
        } else if (kind === 'Compare' && fsharp) {
            text = detail.replace(' == ', ' = ');
        }
        row(kind, line, text);
        previous = key;
        if (omit && step.binding) {
            const { name, value } = step.binding;
            if (kind === 'Return') result = operand(value);
            else if (!omit.has(name)) values.set(name, operand(value));
        }
    }
    return rows.join('\n');
}

module.exports = { span, explain };
