// Run inside a VS Code extension host on the disposable workspace made by smoke.js.
const vscode = require('vscode');
const assert = require('node:assert/strict');
const path = require('node:path');
const fs = require('node:fs');
const { setTimeout: wait } = require('node:timers/promises');

async function until(condition, message, limit = 45000) {
    const end = Date.now() + limit;
    while (!(await condition())) {
        if (Date.now() > end) {
            const diagnostics = JSON.stringify(vscode.languages.getDiagnostics());
            const failure = path.join(vscode.workspace.workspaceFolders[0].uri.fsPath, 'failed');
            fs.writeFileSync(failure, message + '\n' + diagnostics);
            assert.fail(message);
        }
        await wait(100);
    }
}

async function lenses(uri) {
    const all = await vscode.commands.executeCommand('vscode.executeCodeLensProvider', uri);
    return all.filter(lens => lens.command?.command === 'dotnetProve.showMethodProof');
}

async function checkLens(uri, line, expected) {
    let lens;
    await until(async () => {
        lens = (await lenses(uri)).find(item => item.range.start.line === line);
        return lens && expected.test(lens.command.title);
    }, 'Expected lens ' + expected + ' on line ' + (line + 1));
    return lens.command;
}

async function checkExplanation(lens, expected) {
    assert.match(lens.tooltip, /Explain failure/);
    await vscode.commands.executeCommand(lens.command, ...lens.arguments);
    await until(() => vscode.workspace.textDocuments.some(doc =>
        doc.uri.scheme === 'output' && expected.test(doc.getText())), 'Missing failure path ' + expected, 8000);
    await vscode.commands.executeCommand('workbench.action.closePanel');
    await vscode.commands.executeCommand('workbench.action.focusActiveEditorGroup');
}

async function checkCall(editor, fsharp) {
    const doc = editor.document;
    const sample = fsharp ? `module Counter
open System.Diagnostics.Contracts
let next (n: int) =
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() = n)
    n
let run (x: int) =
    Contract.Requires(x >= -1)
    next x
` : `using System.Diagnostics.Contracts;
public static class Counter {
    public static int Next(int n) {
        Contract.Requires(n >= 0);
        Contract.Ensures(Contract.Result<int>() == n);
        return n;
    }
    public static int Run() {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return Counter.Next(-1);
    }
}`;
    await editor.edit(e => e.replace(new vscode.Range(doc.positionAt(0), doc.positionAt(doc.getText().length)), sample));
    const line = fsharp ? 8 : 9;
    const position = new vscode.Position(line, doc.lineAt(line).text.indexOf(fsharp ? 'next' : 'Next') + 1);
    const issues = () => vscode.languages.getDiagnostics(doc.uri).filter(d => d.source === 'DotNetProve');
    await until(() => issues().some(d => d.message.includes('violates Contract.Requires')), 'Expected a call-site violation');
    const issue = issues().find(d => d.message.includes('violates Contract.Requires'));
    assert.equal(doc.getText(issue.range), fsharp ? 'x' : '-1');
    assert.equal(issue.relatedInformation[0].location.range.start.line, 3);
    assert.equal(issue.relatedInformation[0].location.uri.fsPath, doc.uri.fsPath);
    async function hover() {
        const results = await vscode.commands.executeCommand('vscode.executeHoverProvider', doc.uri, position);
        return results.flatMap(h => h.contents.map(c => c.value ?? c)).find(s => s.includes('DotNetProve'));
    }
    const block = await hover();
    // The unsaved F# preview cannot rule out a copied precondition.
    assert.match(block, fsharp ? /Conditional/ : /Proven/);
    assert.match(block, /Requires/);
    assert.match(block, /Ensures/);
    assert.match(block, /violates/);
    const config = vscode.workspace.getConfiguration('dotnetProve', doc.uri);
    const samples = [];
    for (const enabled of [true, false]) {
        if (!enabled) await config.update('contractHover', false, vscode.ConfigurationTarget.Workspace);
        await until(async () => !!(await hover()) === enabled, 'Expected contract hover toggle');
        const times = [];
        for (let i = 0; i < 15; i++) {
            const start = performance.now();
            await hover();
            times.push(performance.now() - start);
        }
        samples.push(times.sort((a,b) => a - b)[7].toFixed(2));
    }
    fs.writeFileSync(path.join(path.dirname(doc.uri.fsPath), 'hover-times'),
        'Median VS Code hover (ms), on / off ' + samples.join(' / '));
    assert.ok(issues().some(d => d.message === issue.message));
    await config.update('contractHover', true, vscode.ConfigurationTarget.Workspace);
    await until(async () => !!(await hover()), 'Expected hover restored');
    await editor.edit(e => e.insert(new vscode.Position(0, 0), '// new edit\n'));
    assert.equal(await hover(), undefined);
    await vscode.commands.executeCommand('workbench.action.files.revert');
}

async function checkFolding(editor, header) {
    const original = editor.document.getText();
    const toggle = () => vscode.commands.executeCommand('dotnetProve.toggleContracts');
    const visible = line => editor.visibleRanges.some(r => r.contains(new vscode.Position(line, 1)));
    await until(() => visible(header + 1), 'Expected the first contract to be visible', 3000);
    await vscode.commands.executeCommand('workbench.action.focusActiveEditorGroup');
    await until(async () => {
        if (vscode.window.activeTextEditor !== editor) return false;
        const ranges = await vscode.commands.executeCommand('vscode.executeFoldingRangeProvider', editor.document.uri);
        return ranges?.some(range => range.start === header && range.end >= header + 3);
    }, 'Expected the native function fold to be ready', 10000);
    // Reproduce an existing 0.1.3 manual fold and exercise the documented
    // one-time cleanup without selecting any other lines.
    const saved = editor.selection;
    const line = editor.document.lineAt(header);
    editor.selection = new vscode.Selection(line.range.start, editor.document.lineAt(header + 2).range.end);
    await wait(150);
    await vscode.commands.executeCommand('editor.createFoldingRangeFromSelection');
    await until(() => !visible(header + 1) && visible(header + 3), 'Expected the old contract fold', 3000);
    editor.selection = new vscode.Selection(line.range.start, line.range.end);
    await vscode.commands.executeCommand('editor.removeManualFoldingRanges');
    editor.selection = saved;
    await until(() => visible(header + 1) && visible(header + 2), 'Old manual fold should be removed', 3000);
    await toggle();
    const compact = () => visible(header) && visible(header + 1) && !visible(header + 2) && visible(header + 3);
    await until(compact, 'Expected the first contract as a separate fold header', 3000);
    const atFunction = { selectionLines: [header], levels: 1 };
    await vscode.commands.executeCommand('editor.fold', atFunction);
    await until(() => visible(header) && !visible(header + 1) && !visible(header + 3),
        'Expected the function fold to include the full body', 3000);
    await vscode.commands.executeCommand('editor.unfold', atFunction);
    await until(compact, 'Expanding the function should preserve the nested contract fold', 3000);
    const issues = () => vscode.languages.getDiagnostics(editor.document.uri).filter(d => d.code === 'PROVE001');
    assert.equal(issues().length, 1);
    await vscode.commands.executeCommand('dotnetProve.check');
    await until(() => !issues().length, 'Proof should restart while folded', 3000);
    await until(() => issues().length === 1, 'Expected proof result while folded');
    assert.ok(compact());
    await toggle();
    await until(() => visible(header + 1) && visible(header + 2), 'Expected both contracts to expand', 3000);
    // After using the toolbar, the normal gutter fold must still hide the body.
    await vscode.commands.executeCommand('editor.fold', atFunction);
    await until(() => visible(header) && !visible(header + 3), 'The function fold only hid contracts', 3000);
    await vscode.commands.executeCommand('editor.unfold', atFunction);
    await until(() => visible(header + 1) && visible(header + 3), 'Expected the full function to expand', 3000);
    assert.equal(editor.document.getText(), original);
    assert.equal(editor.document.isDirty, false);
}

async function checkFix(editor, line, condition, requires = line - 1) {
    const doc = editor.document;
    const cursor = doc.lineAt(line).range.end;
    const actions = await vscode.commands.executeCommand('vscode.executeCodeActionProvider',
        doc.uri, new vscode.Range(cursor, cursor), 'quickfix');
    const fix = actions.find(action => action.title.includes('Strengthen precondition'));
    assert.ok(fix?.edit, 'Expected verified Quick Fix for ' + condition);
    assert.ok(fix.title.includes(condition));
    const disk = fs.readFileSync(doc.fileName, 'utf8');
    assert.ok(await vscode.workspace.applyEdit(fix.edit));
    assert.ok(doc.lineAt(requires).text.includes(' && ' + condition));
    assert.ok(doc.isDirty);
    assert.equal(fs.readFileSync(doc.fileName, 'utf8'), disk);
    await vscode.commands.executeCommand('workbench.action.files.revert');
}

exports.run = async function () {
    const { workspace, languages, window, Uri } = vscode;
    const root = workspace.workspaceFolders[0].uri.fsPath;
    if (fs.existsSync(path.join(root, 'Plain.cs'))) {
        const file = Uri.file(path.join(root, 'Plain.cs'));
        const editor = await window.showTextDocument(file);
        const disk = editor.document.getText();
        const suggestions = async () => (await vscode.commands.executeCommand('vscode.executeCodeLensProvider', file))
            .filter(lens => lens.command?.command === 'dotnetProve.reviewContracts');
        assert.deepEqual(await suggestions(), []);
        await editor.edit(e => e.replace(editor.document.lineAt(2).range, '    public static int Divide(int n) => 100 / n;'));
        await until(() => vscode.extensions.getExtension('novian.dotnetprove')?.isActive, 'Expected extension activation');
        const cursor = new vscode.Position(2, 45);
        const actions = await vscode.commands.executeCommand('vscode.executeCodeActionProvider',
            file, new vscode.Range(cursor, cursor));
        const scoped = actions.filter(a => a.command?.command === 'dotnetProve.suggestContracts');
        assert.deepEqual(scoped.map(a => a.title), ['Suggest contracts for this method · Divide', 'Suggest contracts for this file']);
        const action = scoped[0].command;
        const pending = vscode.commands.executeCommand(action.command, ...action.arguments);
        await until(async () => (await suggestions()).length === 1, 'Expected one scoped discovery result', 120000);
        assert.match((await suggestions())[0].command.tooltip, /n != 0/);
        await vscode.commands.executeCommand('workbench.action.closeQuickOpen');
        await pending;
        assert.equal(editor.document.getText().includes('Contract.Requires'), false);
        const command = vscode.commands.executeCommand('dotnetProve.discoverContracts');
        await until(async () => (await suggestions()).length === 3, 'Expected proved and advisory results on plain methods', 120000);
        const rows = await suggestions();
        assert.match(rows.find(r => r.range.start.line === 1).command.tooltip, /items != null && index >= 0 && index < items.Length/);
        assert.match(rows.find(r => r.range.start.line === 2).command.tooltip, /n != 0/);
        const hint = rows.find(r => r.range.start.line === 3);
        assert.equal(hint.command.title, 'Contracts and unverified suggestions · Review');
        assert.match(hint.command.tooltip, /Throws\(typeof\(global::System\.DivideByZeroException\)\)/);
        assert.doesNotMatch(hint.command.tooltip, /other != null/);
        assert.match(hint.command.tooltip, /d != 0/);
        let completed = false;
        command.then(() => { completed = true; });
        await until(async () => {
            if (!completed) await vscode.commands.executeCommand('workbench.action.closeQuickOpen');
            return completed;
        }, 'Discovery picker did not close');
        await command;
        assert.equal(languages.getDiagnostics(file).filter(d => d.source === 'DotNetProve').length, 0);
        assert.equal(fs.readFileSync(file.fsPath, 'utf8'), disk);
        await editor.edit(e => e.insert(new vscode.Position(0, 0), '// changed\n'));
        await until(async () => !(await suggestions()).length, 'An edit must invalidate discovery');
        fs.writeFileSync(path.join(root, 'passed'), 'Contract discovery checked unsaved code, left the file untouched and cleared stale lenses');
        return;
    }
    if (fs.existsSync(path.join(root, 'src', 'Pricing.cs'))) {
        const file = Uri.file(path.join(root, 'src', 'Pricing.cs'));
        await until(() => vscode.extensions.getExtension('novian.dotnetprove')?.isActive, 'Expected idle activation');
        await wait(1200);
        assert.ok(!fs.existsSync(path.join(root, 'src', 'obj')), 'No .NET marker at the root');
        await window.showTextDocument(file);
        await until(() => languages.getDiagnostics(file).some(d => d.code === 'PROVE001'),
            'Opening a source in an explicit worktree should start checking');
        const duplicate = path.join(root, '.Codex', 'worktrees', 'duplicate', 'Duplicate.csproj');
        fs.appendFileSync(duplicate, '\n');
        await wait(2200);
        assert.ok(!languages.getDiagnostics().some(([uri, ds]) =>
            uri.fsPath.endsWith('Duplicate.csproj') && ds.some(d => d.source === 'DotNetProve')));
        assert.ok(languages.getDiagnostics(file).some(d => d.code === 'PROVE001'));
        fs.writeFileSync(path.join(root, 'passed'), 'Direct checkout checked, 270 nested checkouts ignored');
        return;
    }
    const fsFile = Uri.file(path.join(root, 'Counter.fs'));
    if (fs.existsSync(fsFile.fsPath)) {
        const editor = await window.showTextDocument(fsFile);
        await until(async () => {
            const problems = languages.getDiagnostics(fsFile);
            if (problems.length !== 1 || problems[0].code !== 'PROVE001') return false;
            const hovers = await vscode.commands.executeCommand(
                'vscode.executeHoverProvider', fsFile, new vscode.Position(3, 6));
            return hovers.some(hover => hover.contents.some(part => (part.value ?? part).includes('Contract')));
        }, 'Ionide should resolve Contract with only the intentional overflow diagnostic left');
        assert.ok(fs.existsSync(path.join(root, 'obj', 'project.assets.json')));
        const overflow = () => languages.getDiagnostics(fsFile).some(d =>
            d.severity === vscode.DiagnosticSeverity.Error && d.code === 'PROVE001' &&
            editor.document.getText(d.range) === 'Contract.Ensures' && d.message.includes('n = 2147483647'));
        await until(overflow, 'Expected an overflow error on Ensures before logging');
        await checkExplanation(await checkLens(fsFile, 2, /Failed · n = 2147483647/),
            /Int32 wraps to -2147483648[\s\S]*-2147483648 > 2147483647 → false/);
        await checkCall(editor, true);
        await until(overflow, 'F# revert after hover should restore overflow');
        await checkFix(editor, 4, 'n < System.Int32.MaxValue');
        await until(overflow, 'Revert must restore the F# overflow');
        const saved = fs.readFileSync(fsFile.fsPath, 'utf8');
        await editor.edit(edit => edit.replace(editor.document.lineAt(5).range, '    n'));
        await until(() => languages.getDiagnostics(fsFile).some(d => d.code === 'PROVE001'
            && d.range.start.line === 4 && d.message.includes('n = 0 ')), 'Expected a small unsaved F# counterexample');
        await checkExplanation(await checkLens(fsFile, 2, /Failed · n = 0$/), /0 > 0 → false/);
        assert.ok(editor.document.isDirty);
        assert.equal(fs.readFileSync(fsFile.fsPath, 'utf8'), saved);
        await vscode.commands.executeCommand('workbench.action.files.revert');
        await until(overflow, 'Discarding F# changes must restore the saved overflow diagnostic');
        await editor.edit(edit => edit.insert(new vscode.Position(5, 0),
            '    printf "onur"\n    let x = 5\n    printf "%A" 5\n'));
        await until(() => !overflow(), 'Expected stale diagnostic to clear', 3000);
        await editor.document.save();
        await until(overflow, 'Adding printf should keep the error on Ensures after a fresh check');
        await checkFolding(editor, 2);
        assert.ok(overflow());
        const config = workspace.getConfiguration('dotnetProve', fsFile);
        assert.equal(config.get('inlineCounterexamples'), true);
        await config.update('inlineCounterexamples', false, vscode.ConfigurationTarget.Workspace);
        await checkLens(fsFile, 2, /Failed$/);
        await wait(350);
        assert.ok(overflow(), 'Hiding examples must preserve squiggles without restarting checks');
        await config.update('inlineCounterexamples', true, vscode.ConfigurationTarget.Workspace);
        await editor.edit(edit => edit.replace(editor.document.lineAt(7).range, '    printf "%A" (n / 2)'));
        await editor.document.save();
        await until(() => languages.getDiagnostics(fsFile).some(d => d.source === 'DotNetProve'
            && d.severity === vscode.DiagnosticSeverity.Warning && d.message.includes('Proof skipped for next')
            && d.message.includes('F# formatting') && d.message.includes('PrintfFormat')),
        'Expected a readable skip explanation and the original formatter detail');
        await checkLens(fsFile, 2, /Skipped/);
        fs.writeFileSync(path.join(root, 'passed'), 'Fresh F# project resolved in Ionide, folding and checking passed');
        return;
    }
    const file = Uri.file(path.join(root, 'Pricing.cs'));
    const issues = () => languages.getDiagnostics(file).filter(d => d.source === 'DotNetProve');
    await until(() => issues().length === 1, 'Expected one automatic failure before opening a file');
    assert.ok(fs.existsSync(path.join(root, 'obj', 'project.assets.json')));
    assert.equal(issues()[0].code, 'PROVE001');
    assert.equal(issues()[0].range.start.line, 6);
    if (fs.readFileSync(path.join(root, 'Price.csproj'), 'utf8').includes('ZeroCSharp.Sdk'))
        assert.match(issues()[0].message, /Zero wasm/);
    assert.match(issues()[0].message, /breaks its Ensures.*when n =/);
    const api = vscode.extensions.getExtension('novian.dotnetprove').exports;
    assert.equal(api.apiVersion, 1);
    assert.match(api.getReference('contracts'), /Contract.Requires/);
    await until(() => api.getProofSnapshot(file).state === 'ready', 'Expected a saved snapshot');
    const [method] = api.getProofSnapshot(file).methods;
    assert.equal(method.status, 'failed');
    assert.equal(method.line, 7);
    assert.match(method.detail, /when n = 1 /);
    const editor = await window.showTextDocument(file);
    const lens = await checkLens(file, 3, /Failed · n = 1$/);
    assert.match(lens.tooltip, /Pricing::Half.*\n.*(?:Zero wasm|net10\.0).*nint (32|64).*ms/);
    await checkExplanation(lens, /1 \/ 2 = 0[\s\S]*result = 0/);
    await until(() => issues().some(d => editor.document.getText(d.range) === 'Contract.Ensures'),
        'Expected a squiggle under the contract call', 3000);
    await checkCall(editor, false);
    await until(() => issues().some(d => d.message.includes('n = 1 ') &&
        editor.document.getText(d.range) === 'Contract.Ensures'), 'Expected saved C# proof after reverting the hover sample');
    await checkFolding(editor, 4);
    const disk = fs.readFileSync(file.fsPath, 'utf8');
    if (fs.readFileSync(path.join(root, 'Price.csproj'), 'utf8').includes('ZeroCSharp.Sdk')) {
        const rows = `sealed class NoEscapeAttribute : System.Attribute {}
public static class Rows {
    static string saved;
    static void Retain(string value) => saved = value;
    [NoEscape]
    public static void Save(Arena arena) {
        unsafe {
            using var scope = arena.OpenObjectScope();
            Retain(new string('x', 3));
        }
    }
}`;
        const replaceAll = text => editor.edit(e => e.replace(new vscode.Range(editor.document.positionAt(0),
            editor.document.positionAt(editor.document.getText().length)), text));
        await replaceAll(rows);
        await until(() => issues().some(d => d.message.includes('[NoEscape] possible arena escape through a static field')),
            'Expected a NoEscape diagnostic at the helper store');
        const escape = issues().find(d => d.message.includes('[NoEscape]'));
        assert.equal(escape.range.start.line, 3);
        assert.match(escape.message, /Rows.Save → Rows.Retain/);
        assert.equal(escape.relatedInformation[0].location.range.start.line, 8);
        await checkLens(file, 5, /Failed/);
        await replaceAll(rows.replace("new string('x', 3)", "scope.CopyOut(new string('x', 3))"));
        await checkLens(file, 5, /Proven/);
        assert.equal(issues().length, 0);
        await replaceAll(disk);
        await until(() => issues().some(d => d.message.includes('n = 1 ')), 'Expected the saved contract after the arena check');
    }
    const sample = `using System.Diagnostics.Contracts;
#if !ZERO
sealed class NoAllocAttribute : System.Attribute {}
#endif
public static class Pricing {
    public static int Next(int n) {
        Contract.Requires(n >= 0);
        // Next (nint 64): breaks its Ensures when n = 2147483647
        Contract.Ensures(Contract.Result<int>() > n);
        return n + 1;
    }
    [NoAlloc] public static int Read(int n) => Wrap(n);
    static int Wrap(int n) => Make(n).Length;
    static int[] Make(int n) => new int[2];
}`;
    await editor.edit(e => e.replace(new vscode.Range(editor.document.positionAt(0), editor.document.positionAt(disk.length)), sample));
    await until(() => issues().length === 2, 'Expected allocation and overflow in unsaved source');
    assert.equal(api.getProofSnapshot(file).methods.length, 0, 'A preview is not a saved check');
    const allocation = issues().find(d => d.range.start.line === 13);
    assert.match(allocation.message, /Pricing.Read → Pricing.Wrap → Pricing.Make/);
    assert.deepEqual(allocation.relatedInformation.map(r => r.location.range.start.line), [11, 12]);
    assert.ok(allocation.relatedInformation.every(r => r.location.uri.fsPath === file.fsPath));
    const read = await checkLens(file, 11, /Failed/);
    await checkExplanation(await checkLens(file, 5, /Failed/), /Int32 wraps to -2147483648/);
    assert.match(read.tooltip, /Pricing::Read/);
    assert.equal((await lenses(file)).length, 2);
    await checkFix(editor, 8, 'n < int.MaxValue', 6);
    await until(() => issues().length === 1 && issues()[0].message.includes('n = 1 '), 'Expected saved contract after undo');
    const config = workspace.getConfiguration('dotnetProve');
    assert.equal(config.get('codeLens'), true);
    await config.update('codeLens', false, vscode.ConfigurationTarget.Workspace);
    await until(async () => !(await lenses(file)).length, 'CodeLens should turn off');
    assert.equal(issues().length, 1);
    await config.update('codeLens', true, vscode.ConfigurationTarget.Workspace);
    await checkLens(file, 3, /Failed/);
    assert.equal(config.get('liveChecking'), true);
    assert.equal(config.get('liveDelay'), 1500);
    assert.match(issues()[0].message, /n = 1 /);
    // A paste, then an agent-style workspace edit while the document is dirty.
    await editor.edit(edit => edit.insert(new vscode.Position(7, 0), '        // pasted\n'));
    await wait(750);
    const edits = new vscode.WorkspaceEdit();
    edits.replace(file, editor.document.lineAt(6).range, '        Contract.Ensures(Contract.Result<int>() > n);');
    assert.ok(await workspace.applyEdit(edits));
    await wait(1100);
    assert.equal(issues().length, 0, 'The last edit should reset the debounce');
    assert.equal((await lenses(file)).length, 0, 'Stale lens during debounce');
    await until(() => issues().some(d => d.message.includes('n = 0 ')), 'Expected unsaved C# diagnostics');
    assert.ok(editor.document.isDirty);
    assert.equal(fs.readFileSync(file.fsPath, 'utf8'), disk);
    await config.update('liveChecking', false, vscode.ConfigurationTarget.Workspace);
    await until(() => issues().length === 0, 'Disabling previews must remove live results', 3000);
    await wait(3200);
    assert.equal(issues().length, 0);
    await vscode.commands.executeCommand('workbench.action.files.revert');
    await config.update('liveChecking', true, vscode.ConfigurationTarget.Workspace);
    await until(() => issues().some(d => d.message.includes('n = 1 ')), 'Reverted file should report the saved failure');
    const line = editor.document.lineAt(6);
    const original = line.text;
    const fix = original.replace('* 2 == n', '== n / 2');
    async function replace(text) {
        await editor.edit(builder => builder.replace(editor.document.lineAt(6).range, text));
        await until(() => issues().length === 0, 'Dirty editor still has diagnostics', 3000);
        await editor.document.save();
    }
    const toggleCoverage = () => vscode.commands.executeCommand('dotnetProve.toggleCoverage');
    assert.equal(config.get('lineCoverage'), false);
    assert.equal(await toggleCoverage(), true);
    assert.equal(workspace.getConfiguration('dotnetProve').inspect('lineCoverage').workspaceValue, undefined);
    await replace(fix);
    await checkLens(file, 3, /Proven · <?\d+ ms/);
    assert.equal(issues().length, 0);
    await replace(original);
    await until(() => issues().length === 1, 'Expected a failure after saving');
    assert.equal(await toggleCoverage(), false);
    await until(() => issues().length === 1, 'Expected coverage off with original diagnostics');
    // Clearing during a manual check must cancel the old job and start a
    // clean automatic check. A subsequent save must still be checked.
    await vscode.commands.executeCommand('dotnetProve.check');
    await until(() => !issues().length, 'Expected the manual check to start', 3000);
    await vscode.commands.executeCommand('dotnetProve.clearProofCache');
    await until(() => issues().length === 1, 'Clearing the cache should refresh the project');
    assert.match(issues()[0].message, /breaks its Ensures/);
    assert.equal(config.get('warmBuild'), true);
    await config.update('warmBuild', false, vscode.ConfigurationTarget.Workspace);
    await until(() => !issues().length, 'Changing the build mode should restart checking', 3000);
    await until(() => issues().length === 1, 'Standard build should report the same failure');
    assert.match(issues()[0].message, /breaks its Ensures/);
    await config.update('enabled', false, vscode.ConfigurationTarget.Workspace);
    await until(() => !issues().length, 'Turning off checks should clear diagnostics', 3000);
    await vscode.commands.executeCommand('dotnetProve.clearProofCache');
    assert.equal(issues().length, 0);
    await vscode.commands.executeCommand('dotnetProve.check');
    await until(() => issues().length === 1, 'Manual check should work when automatic checks are off');
    assert.ok(!languages.getDiagnostics().some(([uri, problems]) =>
        uri.fsPath.includes('Duplicate.csproj') && problems.some(d => d.source === 'DotNetProve')),
        'A nested worktree should never be checked');
    fs.writeFileSync(path.join(root, 'passed'), 'DotNetProve extension host checks passed');
};
