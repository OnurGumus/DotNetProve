'use strict';

const { spawn } = require('node:child_process');
const { randomUUID } = require('node:crypto');
const fs = require('node:fs/promises');
const os = require('node:os');
const path = require('node:path');
const { createInterface } = require('node:readline');

// Terminate the entire private process group, including a running solver.
function stop(child) {
    if (!child.pid || child.exitCode !== null || child.signalCode !== null) return;
    if (process.platform === 'win32') {
        spawn('taskkill.exe', ['/pid', String(child.pid), '/t', '/f'], {
            windowsHide: true, stdio: 'ignore'
        }).on('error', () => child.kill());
    } else {
        try { process.kill(-child.pid, 'SIGKILL'); } catch { child.kill('SIGKILL'); }
    }
}

function launch(args, cwd, extra, pipe = false) {
    const env = { ...process.env, DOTNET_PROCESSOR_COUNT: '2', DOTNET_NOLOGO: '1' };
    // A developer's CLI filters must never silently narrow editor checks.
    for (const key of Object.keys(env)) {
        // Windows environment names are case insensitive even after copying.
        if (['PROVE_ONLY', 'PROVE_WIDTHS', 'PROVE_KEEP', 'PROVE_REPORT', 'DOTNETPROVE_CACHE_FILE',
            'DOTNETPROVE_CACHE_CONTEXT'].includes(key.toUpperCase())) delete env[key];
    }
    Object.assign(env, extra);
    const child = spawn('dotnet', args, {
        cwd, env, windowsHide: true, detached: process.platform !== 'win32',
        stdio: [pipe ? 'pipe' : 'ignore', 'pipe', 'pipe']
    });
    child.on('spawn', () => {
        try { os.setPriority(child.pid, os.constants.priority.PRIORITY_BELOW_NORMAL); } catch { /* best effort */ }
    });
    return child;
}

// SDK pins and response files may live above the editor's workspace.
async function buildContext(dir) {
    let pin;
    for (;;) {
        try {
            // Only the command-line build picks up the project's response file.
            await fs.access(path.join(dir, 'Directory.Build.rsp'));
            return undefined;
        } catch (error) {
            if (error.code !== 'ENOENT') throw error;
        }
        if (pin === undefined) {
            const file = path.join(dir, 'global.json');
            try {
                pin = file + '\n' + await fs.readFile(file, 'utf8');
            } catch (error) {
                if (error.code !== 'ENOENT') throw error;
            }
        }
        const parent = path.dirname(dir);
        if (parent === dir) return pin ?? '';
        dir = parent;
    }
}

// The editor serializes checks. Keep at most one private SDK process waiting
// on stdin, without polling. A different project may use a different SDK.
class BuildWorker {
    constructor(idleMs = 60000) {
        this.idleMs = idleMs;
    }

    dispose() {
        const session = this.session;
        if (!session) return;
        this.session = undefined;
        clearTimeout(session.timer);
        if (session.pending) stop(session.child);
        else session.child.stdin.end();
    }

    start(project, extension, pin) {
        const child = launch(['msbuild', path.join(extension, 'tool', 'ProofBuild.proj'),
            '-nologo', '-v:q', '-tl:off', '-m:1', '-nr:false'], path.dirname(project),
            { DOTNET_CLI_USE_MSBUILD_SERVER: '0' }, true);
        const session = { project, pin, child, checks: 0 };
        this.session = session;
        const failed = error => {
            if (this.session === session) this.session = undefined;
            clearTimeout(session.timer);
            session.pending?.reject(error);
        };
        child.on('error', failed);
        child.stdin.on('error', () => stop(child));
        child.on('close', code => failed(new Error('MSBuild worker exited (' + code + ').')));
        createInterface({ input: child.stderr }).on('line', line => session.pending?.log(line));
        createInterface({ input: child.stdout }).on('line', line => {
            const pending = session.pending;
            if (!pending) return;
            if (line === pending.id + ' ok' || line === pending.id + ' failed') {
                session.pending = undefined;
                pending.resolve(line.endsWith(' ok'));
            } else if (line) pending.log(line);
        });
        return session;
    }

    async build(project, extension, properties, signal, log) {
        const pin = await buildContext(path.dirname(project));
        signal.throwIfAborted();
        if (this.session?.project !== project || this.session.pin !== pin) this.dispose();
        if (pin === undefined) return 'standard';
        const session = this.session ?? this.start(project, extension, pin);
        clearTimeout(session.timer);
        const id = randomUUID();
        const cancel = () => stop(session.child);
        signal.addEventListener('abort', cancel, { once: true });
        try {
            const ok = await new Promise((resolve, reject) => {
                session.pending = { id, log, resolve, reject };
                session.child.stdin.write(JSON.stringify({ Id: id, Project: project, Properties: properties }) + '\n');
            });
            signal.throwIfAborted();
            const mode = session.checks++ ? 'warm' : 'cold';
            // Bound task state even in a workspace that is never idle.
            if (session.checks >= 50) this.dispose();
            else session.timer = setTimeout(() => this.dispose(), this.idleMs);
            return ok ? mode : 'failed';
        } finally {
            signal.removeEventListener('abort', cancel);
        }
    }
}

module.exports = { BuildWorker, launch, stop };
