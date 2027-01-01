'use strict';

const fs = require('node:fs/promises');
const path = require('node:path');

const include = '**/{*.cs,*.fs,*.fsi,*.csproj,*.fsproj,*.props,*.targets,global.json,dotnet-prove.json,packages.lock.json,.editorconfig,Directory.Build.rsp}';
// Always match relative to a workspace folder. A worktree opened as a
// folder in its own right is a normal project.
const ignored = /(?:^|[\\/])(?:bin|obj|node_modules|\.git|\.vs|artifacts|\.claude|\.codex|\.worktrees)[\\/]/i;
const isSource = file => /\.(cs|fsi?)$/i.test(file);
const isProject = file => /\.[cf]sproj$/i.test(file);
const isPolicy = file => path.basename(file).toLowerCase() === 'dotnet-prove.json';
const isBuildFile = file => /\.(props|targets|editorconfig)$/i.test(file)
    || /^((global|dotnet-prove|packages\.lock)\.json|Directory\.Build\.rsp)$/i.test(path.basename(file));

const isDotNet = name => isSource(name) || isProject(name)
    || /(?:\.sln[xf]?|^(?:global|dotnet-prove)\.json|^Directory\.Build\.(props|targets|rsp))$/i.test(name);

// No VS Code file search. Inspect only the top level of an unfamiliar
// workspace until a .NET marker, editor or explicit check selects it.
async function discover(roots, selected, log = () => {}, cancelled = () => false) {
    const files = new Set();
    for (const root of roots) {
        const dirs = [root];
        while (dirs.length) {
            if (cancelled()) return [];
            await Promise.all(dirs.splice(-2).map(async dir => {
                let entries;
                try {
                    entries = await fs.readdir(dir, { withFileTypes: true });
                } catch (error) {
                    if (error.code !== 'ENOENT') log('Cannot scan ' + dir + ' — ' + error.message);
                    return;
                }
                if (dir === root && !selected.has(root)) {
                    if (!entries.some(e => e.isFile() && isDotNet(e.name))) return;
                    selected.add(root);
                }
                for (const entry of entries) {
                    const name = entry.name;
                    if (entry.isDirectory()) {
                        if (!ignored.test(name + '/')) dirs.push(path.join(dir, name));
                    } else if (entry.isFile() && (isSource(name) || isProject(name) || isBuildFile(name))) {
                        files.add(path.join(dir, name));
                    }
                }
            }));
        }
    }
    return [...files];
}

function hasContracts(text) {
    // Only a discovery hint. The prover decides what to check from compiled IL.
    const source = text.replace(/\/\/[^\n]*|\/\*[\s\S]*?\*\/|"(?:\\.|[^"\\\n])*"/g, ' ');
    return /\b(?:ArgumentNullException\s*\.\s*ThrowIfNull|ArgumentException\s*\.\s*ThrowIfNullOrEmpty|ArgumentOutOfRangeException\s*\.\s*ThrowIf(?:Negative|Zero))\b/.test(source)
        || /\bContract\s*\.\s*(Requires|Ensures|Invariant|EndContractBlock)\b|\bProve\s*\.\s*(Modifies|ReadOnly|EnsuresPermutation)\b/.test(source)
        || /\busing\s+(?:static\s+|\w+\s*=\s*)System\.Diagnostics\.Contracts\.(?:Contract|PureAttribute)\b/.test(source)
        || /\[<?(?:[^\[\]]*[,;])?\s*(?:(?:return|param|field)\s*:\s*)?(?:global::)?(?:\w+\.)*(?:Prove(?:Fails)?|ConcurrentProve|StateMachine|Aggregate|Trusted|AssumeContract|CheckOwnership|(?:Assume)?BorrowedReceiver|Owned(?:Elements)?|Borrowed(?:Mut)?(?:From)?|NoAlloc|NoEscape|NoOverflow|NoThrow|MustThrow|Throws|EquivalentTo|Deterministic|Pure)(?:Attribute)?\b/.test(source);
}

// A workspace glob misses policies above the open folder. Subscribe to
// each outside candidate before checking its existence, including paths
// where creating a nearer policy would override the current selection.
function policyWatchers(vscode, invalidate) {
    const watchers = new Map();
    return {
        watch(project, file) {
            if (vscode.workspace.getWorkspaceFolder(vscode.Uri.file(file))) return;
            let entry = watchers.get(file);
            if (!entry) {
                const pattern = new vscode.RelativePattern(path.dirname(file), path.basename(file));
                const watcher = vscode.workspace.createFileSystemWatcher(pattern);
                const projects = new Set();
                const changed = () => invalidate(projects);
                watcher.onDidCreate(changed);
                watcher.onDidChange(changed);
                watcher.onDidDelete(changed);
                entry = { watcher, projects };
                watchers.set(file, entry);
            }
            entry.projects.add(project);
        },
        remove(project) {
            for (const [file, { projects, watcher }] of watchers) {
                if (projects.delete(project) && !projects.size) {
                    watcher.dispose();
                    watchers.delete(file);
                }
            }
        },
        dispose() {
            for (const { watcher } of watchers.values()) watcher.dispose();
            watchers.clear();
        }
    };
}

class WorkspaceIndex {
    fsharpPurity = false;
    inferContracts = false;
    files = new Map();
    projects = new Set();
    directories = new Map();
    inputs = new Map();

    preferred(file) {
        if (this.projects.has(file)) return file;
        const owner = /\.(cs|fsi?)$/i.test(file) && this.owners(file).find(project => this.projects.has(project));
        if (owner) return owner;
        // A linked source can be outside the directory of the project using it.
        for (const [project, inputs] of this.inputs) if (inputs.has(file)) return project;
    }

    affects(project, file) {
        if (isPolicy(file)) {
            // A policy only applies below its directory. A nearer policy
            // shadows it, including for siblings in the same solution.
            const directory = path.dirname(file);
            for (let dir = path.dirname(project); ; dir = path.dirname(dir)) {
                if (dir === directory) return true;
                if (dir === path.dirname(dir) || this.files.has(path.join(dir, 'dotnet-prove.json'))) return false;
            }
        }
        return isBuildFile(file) || file === project || this.owners(file).includes(project)
            || !this.inputs.has(project) || this.inputs.get(project).has(file);
    }

    owners(file) {
        let dir = path.dirname(file);
        const extension = /\.cs(proj)?$/i.test(file) ? '.csproj' : '.fsproj';
        while (true) {
            const matches = this.directories.get(dir)?.filter(p => p.toLowerCase().endsWith(extension));
            if (matches?.length) return matches;
            const parent = path.dirname(dir);
            if (parent === dir) return [];
            dir = parent;
        }
    }

    async read(file, document) {
        const old = this.files.get(file);
        if (document) {
            if (old?.version === document.version) return false;
            this.files.set(file, { version: document.version, marker: hasContracts(document.getText()) });
            return true;
        }
        try {
            const { mtimeMs, size } = await fs.stat(file);
            if (old && old.mtimeMs === mtimeMs && old.size === size) return false;
            let marker = false;
            if (!isBuildFile(file)) {
                const text = await fs.readFile(file, 'utf8');
                marker = isProject(file) ? /\bCONTRACTS_FULL\b/.test(text) : hasContracts(text);
            }
            this.files.set(file, { mtimeMs, size, marker });
            return true;
        } catch (error) {
            if (error.code === 'ENOENT') return this.files.delete(file);
            throw error;
        }
    }

    // A periodic scan stats files but reads only changes. Between scans the
    // watcher supplies only the paths it saw, even in a large solution.
    async update(files, full, force = false, log = () => {}, documents = new Map(), cancelled = () => false) {
        const changed = new Set();
        if (full) {
            const present = new Set(files);
            for (const file of this.files.keys()) {
                if (!present.has(file)) {
                    this.files.delete(file);
                    changed.add(file);
                }
            }
        }
        for (let i = 0; i < files.length; i += 12) {
            if (cancelled()) return { queue: [], removed: [] };
            await Promise.all(files.slice(i, i + 12).map(async file => {
                try {
                    if (await this.read(file, documents.get(file))) changed.add(file);
                } catch (error) {
                    log('Cannot scan ' + file + ' — ' + error.message);
                }
            }));
        }
        if (!force && !changed.size) return { queue: [], removed: [] };

        this.directories.clear();
        for (const file of this.files.keys()) {
            if (!isProject(file)) continue;
            const dir = path.dirname(file);
            if (!this.directories.has(dir)) this.directories.set(dir, []);
            this.directories.get(dir).push(file);
        }
        const next = new Set();
        for (const [file, { marker }] of this.files) {
            if (!marker && !this.inferContracts && !(this.fsharpPurity && /\.fsproj$/i.test(file))) continue;
            if (isProject(file)) next.add(file);
            else for (const owner of this.owners(file)) next.add(owner);
        }

        const removed = [...this.projects].filter(project => !next.has(project));
        for (const project of removed) this.inputs.delete(project);
        const queue = new Set();
        for (const project of next) {
            if (force || !this.projects.has(project)) queue.add(project);
        }
        for (const file of changed) {
            if (queue.size === next.size) break;
            if (isPolicy(file)) {
                for (const project of next) if (this.affects(project, file)) queue.add(project);
                continue;
            }
            if (isBuildFile(file)) {
                for (const project of next) queue.add(project);
                break;
            }
            if (next.has(file)) queue.add(file);
            for (const owner of this.owners(file)) if (next.has(owner)) queue.add(owner);
            for (const [project, inputs] of this.inputs) {
                if (inputs.has(file)) queue.add(project);
            }
        }
        this.projects = next;
        return { queue: [...queue], removed };
    }
}

module.exports = { WorkspaceIndex, policyWatchers, discover, include, ignored, isDotNet, isSource };
