'use strict';

const vscode = require('vscode');
const path = require('node:path');
const { checkProject, clearProofCache } = require('./check');
const { quickFixes } = require('./quickFix');
const { unquoteActions } = require('./unquote');
const { lineCoverage } = require('./coverage');
const { proofLenses } = require('./codeLens');
const { registerDiscovery } = require('./discovery');
const { proofApi } = require('./proofApi');
const { contractHovers } = require('./contracts');
const { BuildWorker } = require('./dotnet');
const { toggleContracts } = require('./folding');
const { describeIssue, inlineLabels, renderExamples, statusText } = require('./presentation');
const { WorkspaceIndex, policyWatchers, discover, include, ignored, isDotNet, isSource } = require('./workspace');

function activate(context) {
    const { workspace, window, commands, languages, Uri, Range, Diagnostic, DiagnosticSeverity } = vscode;
    if (!workspace.isTrusted || !context.storageUri) return;

    const logChannel = window.createOutputChannel('DotNetProve');
    const log = line => logChannel.appendLine(line);
    const diagnostics = languages.createDiagnosticCollection('DotNetProve');
    const examples = window.createTextEditorDecorationType({
        after: { margin: '0 0 0 1.5em', color: new vscode.ThemeColor('editorError.foreground') },
        rangeBehavior: vscode.DecorationRangeBehavior.ClosedClosed
    });
    const labels = new Map();
    const status = window.createStatusBarItem(vscode.StatusBarAlignment.Left, 0);
    status.command = 'dotnetProve.output';
    const index = new WorkspaceIndex();
    const worker = new BuildWorker();
    const results = new Map();
    const lenses = proofLenses(vscode, results);
    const pending = new Set();
    const changes = new Set();
    const settings = () => workspace.getConfiguration('dotnetProve');
    const overlay = lineCoverage(vscode, context, settings, configure);
    const fixes = quickFixes(vscode, context, results, settings, log, diagnostics);
    let active, debounce, interval, lastTiming;
    let scanning = false, rescan = false, force = false, disposed = false, clearing = false;
    let generation = 0;
    const live = () => settings().get('enabled') && settings().get('liveChecking');
    const selected = new Set();
    const roots = () => (workspace.workspaceFolders ?? []).filter(f => f.uri.scheme === 'file').map(f => f.uri.fsPath);
    if (vscode.lm?.registerMcpServerDefinitionProvider && vscode.McpStdioServerDefinition) {
        const changedRoots = new vscode.EventEmitter();
        context.subscriptions.push(changedRoots,
            workspace.onDidChangeWorkspaceFolders(() => changedRoots.fire()),
            vscode.lm.registerMcpServerDefinitionProvider('dotnetProve.mcp', {
                onDidChangeMcpServerDefinitions: changedRoots.event,
                provideMcpServerDefinitions: () => roots().map(root => new vscode.McpStdioServerDefinition(
                    'DotNetProve (' + root + ')', 'dotnet',
                    [context.asAbsolutePath('tool/DotNetProve.dll'), 'mcp', '--root', root],
                    {}, context.extension.packageJSON.version))
            }));
    }
    const folder = uri => uri.scheme === 'file' && !ignored.test(workspace.asRelativePath(uri, false))
        && workspace.getWorkspaceFolder(uri)?.uri.fsPath;
    const source = uri => isSource(uri.fsPath) && !!folder(uri);

    function select(uri) {
        const root = folder(uri);
        if (!root || selected.has(root) || !isDotNet(path.basename(uri.fsPath))) return false;
        selected.add(root);
        return true;
    }

    function dirtySources() {
        const docs = new Map();
        if (live()) {
            for (const doc of workspace.textDocuments)
                if (doc.isDirty && source(doc.uri)) docs.set(doc.uri.fsPath, doc);
        }
        return docs;
    }

    function showStatus(text, tooltip) {
        status.text = text;
        status.tooltip = tooltip + ' • Click for output';
        status.show();
    }

    function decorate(editors = window.visibleTextEditors) {
        overlay.decorate(editors);
        for (const editor of editors) {
            const doc = editor.document;
            if (doc.uri.scheme === 'file' && /\.(cs|fsi?)$/i.test(doc.fileName)) {
                const label = labels.get(doc.uri.fsPath);
                renderExamples(vscode, editor, examples, label?.items, label?.version);
            }
        }
    }

    function publish() {
        overlay.update(results);
        lenses.update();
        // A linked file can have diagnostics from several projects. Keep each
        // distinct failure at a location, even if multiple frameworks report it.
        const byFile = new Map();
        const inputs = new Map();
        const open = new Map(workspace.textDocuments.map(doc => [doc.uri.fsPath, doc]));
        for (const { issues, versions } of results.values()) {
            for (const issue of issues) {
                const { file, line, column, code, warning } = issue;
                const doc = open.get(file);
                if (versions?.get(file) !== (doc?.isDirty ? doc.version : undefined)) continue;
                const summary = describeIssue(issue);
                const { witness } = summary;
                const message = issue.violation?.message ?? summary.message;
                const site = issue.violation?.range;
                if (witness) {
                    if (!inputs.has(file)) inputs.set(file, []);
                    inputs.get(file).push({ line: site?.line ?? line, witness });
                }
                const start = new vscode.Position(line, column);
                const range = site ? new Range(site.line, site.column, site.line, site.column + site.length)
                    : doc?.getWordRangeAtPosition(start, /Contract\.\w+|\w+/g)
                    ?? new Range(line, column, line, column + 1);
                const severity = warning ? DiagnosticSeverity.Warning : DiagnosticSeverity.Error;
                const chain = issue.trace?.map(frame => frame.method.replace('::', '.')).join(' → ');
                const diagnostic = new Diagnostic(range, [message, chain, issue.runtime].filter(Boolean).join('\n'), severity);
                if (issue.violation) {
                    const clause = issue.violation.clause;
                    const location = new vscode.Location(Uri.file(clause.file), new vscode.Position(clause.line, clause.column));
                    diagnostic.relatedInformation = [new vscode.DiagnosticRelatedInformation(location,
                        'Precondition declared here: ' + clause.expression)];
                } else if (issue.trace) {
                    diagnostic.relatedInformation = issue.trace.slice(0, -1).flatMap((frame, i) => {
                        if (!frame.file) return [];
                        const location = new vscode.Location(Uri.file(frame.file), new vscode.Position(frame.line, frame.column));
                        return [new vscode.DiagnosticRelatedInformation(location,
                            frame.method.replace('::', '.') + ' calls ' + issue.trace[i + 1].method.replace('::', '.'))];
                    });
                }
                diagnostic.code = code;
                diagnostic.source = 'DotNetProve';
                if (!byFile.has(file)) byFile.set(file, new Map());
                byFile.get(file).set(JSON.stringify([line, column, code, issue.message, issue.runtime, issue.trace, issue.violation]), diagnostic);
            }
        }
        diagnostics.clear();
        diagnostics.set([...byFile].map(([file, group]) => [Uri.file(file), [...group.values()]]));
        labels.clear();
        for (const [file, items] of inputs) {
            const doc = open.get(file);
            labels.set(file, { items: inlineLabels(items), version: doc?.isDirty ? doc.version : undefined });
        }
        decorate();
    }

    async function drain() {
        if (active || disposed || scanning || debounce || clearing) return;
        if (!pending.size) {
            if (!results.size) return status.hide();
            showStatus(statusText(results.values()),
                'Last check in ' + results.size + (results.size === 1 ? ' project.' : ' projects.')
                + ' Each target framework is counted separately.' + (lastTiming ? '\n' + lastTiming : ''));
            return;
        }

        const file = window.activeTextEditor?.document.uri.fsPath;
        const preferred = file && index.preferred(file);
        const project = pending.has(preferred) ? preferred : pending.values().next().value;
        pending.delete(project);
        const controller = new AbortController();
        const snapshots = new Map(), versions = new Map();
        for (const [file, doc] of dirtySources()) {
            if (!index.affects(project, file)) continue;
            snapshots.set(file, doc.getText());
            versions.set(file, doc.version);
        }
        active = { project, controller, versions };
        const name = workspace.asRelativePath(project) + (versions.size ? ' (unsaved)' : '');
        showStatus('$(sync~spin) Prove', 'Checking ' + name);
        log('\nChecking ' + name);
        const limit = settings().get('projectTimeout');
        const timer = setTimeout(() => controller.abort(new Error('Check exceeded ' + limit + ' seconds.')), limit * 1000);
        try {
            active.work = checkProject({
                project, extension: context.extensionPath, cache: context.storageUri.fsPath,
                watchPolicy: file => {
                    if (!controller.signal.aborted) policies.watch(project, file);
                },
                signal: controller.signal, timeout: settings().get('timeout'), log, snapshots,
                fsharpPurity: settings().get('fsharpPurity'), inferContracts: settings().get('inferContracts'),
                restoreMissingAssets: settings().get('restoreMissingAssets'),
                worker: settings().get('enabled') && settings().get('warmBuild')
                    && (!preferred || preferred === project) ? worker : undefined,
                proofCache: settings().get('proofCache'), lineCoverage: overlay.enabled()
            });
            const { inputs, issues, counts, timing, proofs, methods, calls, coverage } = await active.work;
            controller.signal.throwIfAborted();
            lastTiming = name + ' — ' + timing.totalMs + ' ms total (' + timing.buildMs + ' ms ' + timing.mode + ' build, '
                + timing.proofMs + ' ms verification)'
                + (timing.requests ? '\nReused ' + timing.reused + ' of ' + timing.requests + ' solver requests.' : '');
            index.inputs.set(project, inputs);
            results.set(project, { issues, counts, versions, proofs, methods, calls, coverage });
        } catch (error) {
            if (error.name === 'AbortError' || controller.signal.reason?.name === 'AbortError') return;
            lastTiming = undefined;
            const message = error.code === 'ENOENT' && error.path === 'dotnet'
                ? 'Install the .NET 10 SDK or newer and make dotnet available on PATH.'
                : error.message;
            log(name + ' — ' + message);
            results.set(project, {
                // Don't fill Problems with transient syntax errors while typing.
                issues: versions.size && message.startsWith('Build failed') ? []
                    : [{ file: project, line: 0, column: 0, code: 'CHECK', warning: true, message }],
                versions,
                counts: { errors: 1 }
            });
        } finally {
            clearTimeout(timer);
            active = undefined;
            if (!disposed) {
                publish();
                void drain();
            }
        }
    }

    async function scan() {
        debounce = undefined;
        if (disposed || scanning) return;
        scanning = true;
        const current = generation;
        const full = rescan;
        const manual = force;
        const batch = [...changes];
        changes.clear();
        rescan = force = false;
        try {
            const cancelled = () => disposed || current !== generation;
            const files = full ? await discover(roots(), selected, log, cancelled) : batch;
            if (cancelled()) return;
            const { queue, removed } = await index.update(files, full, manual, log, dirtySources(), cancelled);
            if (cancelled()) return;
            for (const project of [...removed, ...queue]) {
                fixes.reset();
                if (active?.project === project) active.controller.abort();
                pending.delete(project);
                results.delete(project);
            }
            for (const project of removed) policies.remove(project);
            if (removed.includes(worker.session?.project)) worker.dispose();
            for (const project of queue) pending.add(project);
            if (queue.length || removed.length) publish();
            if (manual && !index.projects.size) log('No projects with Code Contracts or proof annotations found.');
        } catch (error) {
            log('Workspace scan failed — ' + error.message);
        } finally {
            scanning = false;
            if (!disposed && !debounce && (changes.size || rescan)) schedule(rescan, force);
            void drain();
        }
    }

    function schedule(full = false, manual = false, typing = false) {
        if (disposed || (!manual && !settings().get('enabled'))) return;
        rescan ||= full;
        force ||= manual;
        if (full && !manual && debounce) return;
        clearTimeout(debounce);
        debounce = setTimeout(scan, manual ? 0 : settings().get(typing ? 'liveDelay' : 'delay'));
    }

    function changed(uri, typing = false, editorChange = false) {
        const root = folder(uri);
        if (!root) return;
        const automatic = settings().get('enabled');
        if (!selected.has(root)) {
            if (automatic && select(uri)) schedule(true);
            return;
        }
        fixes.reset();
        if (automatic) changes.add(uri.fsPath);
        // Cancel immediately, before the debounce, so an obsolete result
        // cannot replace the diagnostics for a newer save.
        if (active && (active.versions.has(uri.fsPath) || index.affects(active.project, uri.fsPath))) {
            if (automatic) pending.add(active.project);
            active.controller.abort();
        }
        // A workspace edit can be reverted before the live timer fires. In
        // that case the disk index is unchanged, but its squiggles were cleared.
        if (!automatic || editorChange || typing || index.files.get(uri.fsPath)?.version !== undefined) {
            let stale = false;
            for (const [project, result] of results) {
                if (result.versions?.has(uri.fsPath) || index.affects(project, uri.fsPath)) {
                    results.delete(project);
                    if (automatic) pending.add(project);
                    stale = true;
                }
            }
            if (stale) {
                publish();
                if (!automatic && !results.size) status.hide();
            }
        }
        schedule(false, false, typing);
    }

    async function clearCache() {
        if (clearing) return;
        clearing = true;
        try {
            if (active) {
                active.controller.abort();
                await active.work.catch(() => {});
            }
            clearDiscovery();
            await clearProofCache(context.storageUri.fsPath);
            await clearProofCache(path.join(context.storageUri.fsPath, 'discovery'));
            log('Cleared the workspace proof cache.');
            window.setStatusBarMessage('DotNetProve cleared the proof cache.', 3000);
        } finally {
            clearing = false;
            if (!disposed) configure();
        }
    }

    function configure() {
        index.fsharpPurity = settings().get('fsharpPurity');
        index.inferContracts = settings().get('inferContracts');
        fixes.reset();
        generation++;
        changes.clear();
        policies.dispose();
        rescan = force = false;
        clearInterval(interval);
        clearTimeout(debounce);
        debounce = undefined;
        active?.controller.abort();
        worker.dispose();
        pending.clear();
        results.clear();
        overlay.update(results);
        lenses.update();
        lastTiming = undefined;
        diagnostics.clear();
        labels.clear();
        decorate();
        status.hide();
        if (settings().get('enabled')) {
            for (const doc of workspace.textDocuments) select(doc.uri);
            const seconds = settings().get('scanInterval');
            if (seconds) interval = setInterval(() => {
                if (!scanning) schedule(true);
            }, Math.max(15, seconds) * 1000);
            schedule(true, true);
        }
    }

    const policies = policyWatchers(vscode, projects => {
        if (disposed) return;
        fixes.reset();
        for (const project of projects) {
            if (active?.project === project) active.controller.abort();
            results.delete(project);
            if (settings().get('enabled')) pending.add(project);
        }
        publish();
        schedule();
    });
    const watcher = workspace.createFileSystemWatcher(include);
    const clearDiscovery = registerDiscovery(vscode, context, roots, source, settings, log, watcher);
    context.subscriptions.push(logChannel, diagnostics, examples, status, overlay, watcher, policies, fixes, lenses, ...unquoteActions(vscode, results), contractHovers(vscode, results),
        window.onDidChangeVisibleTextEditors(decorate),
        watcher.onDidCreate(changed), watcher.onDidChange(changed), watcher.onDidDelete(changed),
        workspace.onDidSaveTextDocument(doc => {
            if (vscode.languages.match({ scheme: 'file', pattern: include }, doc)) changed(doc.uri, false, true);
        }),
        workspace.onDidChangeTextDocument(({ document, contentChanges }) => {
            if (live() && source(document.uri)) {
                changed(document.uri, document.isDirty, true);
                return;
            }
            if (source(document.uri)) {
                if (contentChanges.length) fixes.reset();
                overlay.decorate(window.visibleTextEditors.filter(editor => editor.document === document));
                lenses.update();
            }
            if (!document.isDirty || !diagnostics.has(document.uri)) return;
            diagnostics.delete(document.uri);
            if (labels.delete(document.uri.fsPath)) {
                decorate(window.visibleTextEditors.filter(editor => editor.document === document));
            }
        }),
        workspace.onDidOpenTextDocument(doc => {
            if (settings().get('enabled') && select(doc.uri)) schedule(true);
            if (doc.isDirty && live() && source(doc.uri)) changed(doc.uri, true);
            if (diagnostics.has(doc.uri)) publish();
        }),
        workspace.onDidCloseTextDocument(doc => {
            if (live() && source(doc.uri) && (doc.isDirty || index.files.get(doc.uri.fsPath)?.version !== undefined))
                changed(doc.uri);
            if (results.size && /\.[cf]s$/i.test(doc.fileName)) publish();
        }),
        workspace.onDidChangeWorkspaceFolders(({ removed }) => {
            for (const folder of removed) selected.delete(folder.uri.fsPath);
            for (const doc of workspace.textDocuments) select(doc.uri);
            schedule(true);
        }),
        workspace.onDidChangeConfiguration(async e => {
            if (!e.affectsConfiguration('dotnetProve')) return;
            if (e.affectsConfiguration('dotnetProve.lineCoverage')) {
                await overlay.resetPreference();
                if (!disposed) configure();
                return;
            }
            if (e.affectsConfiguration('dotnetProve.codeLens') || e.affectsConfiguration('dotnetProve.inlineCounterexamples'))
                lenses.update();
            if (['enabled', 'inferContracts', 'fsharpPurity', 'liveChecking', 'liveDelay', 'restoreMissingAssets', 'proofCache', 'warmBuild', 'delay', 'scanInterval', 'timeout', 'projectTimeout']
                .some(key => e.affectsConfiguration('dotnetProve.' + key))) configure();
            else decorate();
        }),
        commands.registerCommand('dotnetProve.check', () => {
            for (const root of roots()) selected.add(root);
            schedule(true, true);
        }),
        commands.registerCommand('dotnetProve.clearProofCache', clearCache),
        commands.registerCommand('dotnetProve.toggleContracts', () => toggleContracts(vscode)),
        commands.registerCommand('dotnetProve.output', () => logChannel.show()),
        { dispose() {
            disposed = true;
            active?.controller.abort();
            worker.dispose();
            clearTimeout(debounce);
            clearInterval(interval);
        } }
    );
    configure();
    return proofApi({
        enabled: () => !disposed && workspace.isTrusted && settings().get('enabled'),
        source, index, results,
        busy: () => !!(debounce || scanning || clearing || changes.size || rescan),
        dirty: project => workspace.textDocuments.some(doc => doc.isDirty && source(doc.uri)
            && index.affects(project, doc.uri.fsPath))
    });
}

module.exports = { activate };
