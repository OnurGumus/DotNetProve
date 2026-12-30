'use strict';

// Leave a token for literals so a line containing just a string is still code.
// Keep line numbers intact while ignoring parentheses and calls inside literals.
function codeLines(text, fsharp) {
    const tokens = fsharp
        ? /\/\/[^\n]*|\(\*[\s\S]*?(?:\*\)|$)|"""[\s\S]*?(?:"""|$)|@"(?:[^"]|"")*"|"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)'/g
        : /\/\/[^\n]*|\/\*[\s\S]*?(?:\*\/|$)|"""[\s\S]*?(?:"""|$)|@"(?:[^"]|"")*"|"(?:[^"\\\n]|\\.)*"|'(?:[^'\\]|\\.)'/g;
    return text.replace(tokens, token => {
        const marker = token.startsWith('/') || token.startsWith('(*') ? ' ' : '#';
        return token.replace(/[^\n]+/g, marker);
    }).split('\n').map(line => line.trim());
}

const call = /^(?:(?:global(?:::|\.))?System\.Diagnostics\.Contracts\.)?Contract\.(?:Requires|Ensures)\s*(?:<[^<>]+>\s*)?\(/;

function contractRanges(text, fsharp, includeSingle = false) {
    const lines = codeLines(text, fsharp);
    const ranges = [];
    let group;
    for (let i = 0; i < lines.length; i++) {
        if (!lines[i]) continue;
        const match = call.exec(lines[i]);
        if (!match) {
            group = undefined;
            continue;
        }
        const first = i;
        let depth = 1;
        let j = match[0].length;
        // A fold must end at a complete standalone call, never in the method body.
        while (depth && i < lines.length) {
            while (depth && j < lines[i].length) {
                const ch = lines[i][j++];
                if (ch === '(') depth++;
                if (ch === ')') depth--;
            }
            if (depth) { i++; j = 0; }
        }
        if (depth) break;
        const tail = lines[i].slice(j).trim();
        if (tail !== ';' && !(fsharp && tail === '')) {
            group = undefined;
            continue;
        }
        // VS Code keeps one fold per starting line. The preceding line often
        // owns the whole function, so the first contract is our fold header.
        if (group) group.end = i;
        else {
            group = { start: first, end: i };
            ranges.push(group);
        }
    }
    return includeSingle ? ranges : ranges.filter(r => r.start < r.end);
}

const folded = new WeakSet();

async function toggleContracts({ window, workspace, commands, Selection, TextEditorRevealType }) {
    const editor = window.activeTextEditor;
    if (!editor || !/\.[cf]s$/i.test(editor.document.fileName)) return;
    const doc = editor.document;
    if (!workspace.getConfiguration('editor', doc).get('folding', true)) {
        window.setStatusBarMessage('Enable editor.folding to fold contracts.', 4000);
        return;
    }
    const ranges = contractRanges(doc.getText(), /\.fs$/i.test(doc.fileName));
    if (!ranges.length) {
        window.setStatusBarMessage('DotNetProve: Folding needs at least two lines of contracts.', 3000);
        return;
    }
    // Gutter clicks and navigating to a diagnostic may have expanded the
    // contracts. Use the last command for blocks outside the viewport.
    const viewport = editor.visibleRanges;
    const expanded = ranges.every(r => viewport.some(v => v.start.line <= r.start + 1 && r.end <= v.end.line));
    const collapsed = ranges.some(r => viewport.some((v, i) =>
        v.end.line === r.start && viewport[i + 1]?.start.line === r.end + 1));
    if (collapsed || (folded.has(editor) && !expanded)) {
        await commands.executeCommand('editor.unfold', {
            levels: 1, selectionLines: ranges.map(r => r.start)
        });
        folded.delete(editor);
        return;
    }

    // Create a nested fold without changing the language's other fold ranges.
    const saved = editor.selections;
    editor.selections = ranges.map(({ start, end }) =>
        new Selection(start, 0, end, doc.lineAt(end).text.length));
    try {
        await commands.executeCommand('editor.createFoldingRangeFromSelection');
        folded.add(editor);
    } finally {
        const visible = pos => {
            const block = ranges.find(r => r.start < pos.line && pos.line <= r.end);
            return block ? doc.lineAt(block.start).range.end : pos;
        };
        editor.selections = saved.map(s => new Selection(visible(s.anchor), visible(s.active)));
        // The native command scrolls to the last selection, possibly far away.
        if (viewport.length) editor.revealRange(doc.lineAt(viewport[0].start.line).range, TextEditorRevealType.AtTop);
    }
}

module.exports = { codeLines, contractRanges, toggleContracts };
