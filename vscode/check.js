'use strict';

const { launch, stop } = require('./dotnet');
const { createHash } = require('node:crypto');
const fs = require('node:fs/promises');
const path = require('node:path');
const { addCounts, proofCounts, proofKind, inconclusive } = require('./presentation');
const { indexContracts } = require('./contracts');

function run(args, cwd, signal, log, solverEnv = {}, onLine) {
    signal.throwIfAborted();
    return new Promise((resolve, reject) => {
        const child = launch(args, cwd, solverEnv);
        const cancel = () => stop(child);
        signal.addEventListener('abort', cancel, { once: true });
        child.on('error', reject);
        let stdout = '', stderr = '';
        let offset = 0;
        child.stdout.setEncoding('utf8').on('data', chunk => {
            stdout += chunk;
            if (!onLine || signal.aborted) return;
            let end;
            while ((end = stdout.indexOf('\n', offset)) !== -1) {
                const line = stdout.slice(offset, end);
                offset = end + 1;
                try { onLine(line); }
                catch (error) { log('Could not preview discovery result. ' + error.message); }
            }
        });
        child.stderr.setEncoding('utf8').on('data', chunk => { stderr += chunk; });
        child.on('close', code => {
            signal.removeEventListener('abort', cancel);
            if (signal.aborted) return reject(signal.reason);
            if (stdout) log(stdout.trimEnd());
            if (stderr) log(stderr.trimEnd());
            resolve({ code, stdout, stderr, output: stdout + '\n' + stderr });
        });
    });
}

function parseReport(output, project, proofs = [], run, methods = [], target, bindings = [], coverage = []) {
    const issues = [];
    let points = [];
    let proof;
    for (const row of output.split(/\r?\n/)) {
        if (row.startsWith('PROVE_COVERAGE ')) {
            const mapping = JSON.parse(row.slice('PROVE_COVERAGE '.length));
            const declarations = new Set(mapping.declarations);
            points = mapping.points.map((at, id) => ({
                file: path.resolve(path.dirname(project), at.file), line: at.line - 1, target, hits: [],
                declaration: declarations.has(id), widths: mapping.widths
            }));
            // Negative IDs are outgoing branches, grouped under the
            // source point without changing the line denominator.
            for (const [i, { point: id, unmapped }] of (mapping.branches ?? []).entries()) {
                const edge = { hits: [], unmapped };
                points[~i] = edge;
                (points[id].branches ??= []).push(edge);
            }
            for (const point of points) coverage.push(point);
            continue;
        }
        if (row.startsWith('PROVE_EDITOR ')) {
            const { name, file, line, ms, result, explanations, suggestions, bindings: calls,
                reached, dataflow, uncheckedPoints, undecidedPoints, coverageConditional, ...identity } = JSON.parse(row.slice(13));
            proof = { ...identity, run };
            proofs.push(proof);
            if ((reached?.length || dataflow) && proof.ok && result) {
                // Policy approval can earn a proof badge. The evidence still relies on assumptions.
                const kind = coverageConditional ? 'conditional' : proofKind(proof, result);
                const hit = { method: proof.method, width: proof.width, kind };
                if (['proved', 'bounded', 'conditional'].includes(kind)) {
                    for (const id of reached ?? []) points[id]?.hits.push(hit);
                    if (dataflow) {
                        const checked = { ...hit, analysis: dataflow.analysis, assumption: kind === 'conditional' ? result : undefined };
                        for (const id of dataflow.points) points[id]?.hits.push(checked);
                    }
                }
            }
            for (const id of undecidedPoints ?? []) {
                if (points[id]) (points[id].notes ??= []).push(
                    proof.method + ' · ' + proof.width + '-bit · No solver answer within the coverage budget.');
            }
            if (!proof.ok && uncheckedPoints) {
                for (const id of uncheckedPoints)
                    if (points[id]) (points[id].notes ??= []).push(proof.method + ' · ' + result);
            }
            if (calls) {
                for (const { at } of [...calls.conditions, ...calls.locations])
                    at.file = path.resolve(path.dirname(project), at.file);
                bindings.push({ ...calls, proof, name, result, target });
            }
            if (file && line > 0 && name && result) {
                methods.push({ proof, name, target, file: path.resolve(path.dirname(project), file),
                    line: line - 1, ms, result, explanations, ...(suggestions && { suggestions }) });
            }
            continue;
        }
        if (row === 'PROVE_FAILURE' && issues.length) {
            issues.at(-1).lineFailure = true;
            continue;
        }
        if (row.startsWith('PROVE_REQUIRE ') && issues.length) {
            issues.at(-1).requirement = JSON.parse(row.slice(14));
            continue;
        }
        if (row.startsWith('PROVE_TRACE ') && issues.length) {
            issues.at(-1).trace = JSON.parse(row.slice(12)).map(frame => ({
                method: frame.method,
                file: frame.file && path.resolve(path.dirname(project), frame.file),
                line: Math.max(0, frame.line - 1), column: Math.max(0, frame.column - 1)
            }));
            continue;
        }
        const match = /^(.+?): (error|warning) (PROVE\d+): (.+)$/.exec(row);
        if (!match) continue;
        const [, place, severity, code, message] = match;
        const source = /^(.+)\((\d+),(\d+)\)$/.exec(place);
        issues.push({
            file: source ? path.resolve(path.dirname(project), source[1]) : project,
            line: source ? Math.max(0, Number(source[2]) - 1) : 0,
            column: source ? Math.max(0, Number(source[3]) - 1) : 0,
            code, message, ...(proof && { proof }),
            warning: severity === 'warning' || code === 'PROVE003' || /\(nint \d+\): skipped:/.test(message)
                || inconclusive(message.replace(/^.+? \(nint \d+\): /, ''))
        });
    }
    return issues;
}

// The proof build restores into private storage. Ionide and other language
// services need NuGet's normal assets in the project instead. The common
// path costs one file check and no extra process after the first restore.
const assetsPaths = new Map();

async function restoreIfMissing(project, signal, log) {
    const cwd = path.dirname(project);
    const assets = assetsPaths.get(project) ?? path.join(cwd, 'obj', 'project.assets.json');
    try {
        await fs.access(assets);
        return;
    } catch (error) {
        if (error.code !== 'ENOENT') throw error;
    }

    log('Restoring missing project assets for ' + project);
    const result = await run([
        'restore', project, '--disable-parallel', '--verbosity', 'quiet', '-m:1', '-nr:false',
        '-getProperty:MSBuildProjectExtensionsPath'
    ], cwd, signal, log);
    if (result.code !== 0) throw new Error('Project restore failed. See DotNetProve output.');

    // Remember custom intermediate directories without evaluating MSBuild
    // again on every save. Check the file again in case obj was cleaned.
    const directory = result.stdout.trim().split(/\r?\n/).at(-1);
    if (directory) assetsPaths.set(project, path.resolve(cwd, directory, 'project.assets.json'));
}

const cacheFolder = cache => path.join(cache, 'solver-cache');

async function clearProofCache(cache) {
    await fs.rm(cacheFolder(cache), { recursive: true, force: true });
}

// ZeroCSharp.Sdk compiles once for all native targets. Match its runtime
// variants, sharing a proof only when both zerocore and nint width match.
function proofRuns(assembly, zero, platform) {
    if (!zero || zero.dotnetDir) {
        // PlatformTarget is evaluated separately for each inner build.
        // AnyCPU retains the CLI default. Zero native targets use their SDK mapping below.
        const arch = platform?.trim().toLowerCase();
        const width = ['x86', 'arm', 'arm32'].includes(arch) ? '32'
            : ['x64', 'arm64', 'ia64'].includes(arch) ? '64' : undefined;
        const args = width ? ['--widths', width] : [];
        for (const file of zero?.refs ?? []) args.push('--ref', file);
        return [{ assembly, args, width,
            ...(zero && { targets: ['dotnet'], dotnetDir: zero.dotnetDir }) }];
    }
    const { refDir, targets, refs } = zero;
    const runs = new Map();
    for (const target of targets.split(',')) {
        let variant, width = '64';
        switch (target) {
            case 'linux-x64': case 'linux-arm64': case 'osx-arm64':
            case 'iossimulator-arm64': case 'android-arm64':
                break;
            case 'win-x64': case 'win-arm64': case 'uefi-x64': case 'uefi-arm64':
                variant = 'llp64';
                break;
            case 'c64': case 'cx16': case 'wasm': case 'pico2': case 'r4':
                variant = target === 'pico2' || target === 'r4' ? 'arm' : target;
                width = '32';
                break;
            default:
                throw new Error('Unknown Zero C# target "' + target + '". Set ZeroTarget to a supported SDK target.');
        }
        const core = path.join(variant ? path.join(refDir, '..', 'native', variant) : refDir, 'System.Private.CoreLib.dll');
        if (!runs.has(core)) {
            // F# sees zerocore as System.Runtime.dll. Reading it a second
            // time would make calls into the runtime ambiguous.
            const args = ['--corelib', core, '--widths', width, '--no-neighbours'];
            for (const file of refs) {
                if (!/^System\.(Private\.CoreLib|Runtime)\.dll$/i.test(path.basename(file))) args.push('--ref', file);
            }
            runs.set(core, { assembly, args, targets: [], core, width });
        }
        runs.get(core).targets.push(target);
    }
    return [...runs.values()];
}

async function checkProject(options) {
    const result = await checkSources(options);
    result.coverage = result.coverage.filter(point => result.inputs.has(point.file));
    const before = performance.now();
    result.calls = await indexContracts(result, options.snapshots, options.signal);
    delete result.bindings;
    result.timing.contractMs = performance.now() - before;
    result.timing.totalMs += Math.round(result.timing.contractMs);
    return result;
}

function* bindingLocations(bindings) {
    for (const binding of bindings) {
        for (const { at } of binding.conditions) yield at;
        for (const { at } of binding.locations) yield at;
    }
}

async function checkSources(options) {
    const { cache, project, snapshots, signal } = options;
    const dir = path.join(cache, createHash('sha256').update(project).digest('hex').slice(0, 16));
    if (!snapshots?.size && !options.suggest) return check(options, dir);

    // Never let an unsaved DLL satisfy a later incremental build of saved
    // sources. Discard the entire preview, including symbols, on every exit.
    await fs.mkdir(cache, { recursive: true });
    const temp = await fs.mkdtemp(path.join(cache, 'preview-'));
    const originals = new Map();
    const copies = new Map();
    try {
        // Restarting discovery can overlap a canceled build. Even with saved
        // sources, isolate its manifest and outputs but keep proof identities stable.
        if (!snapshots?.size) return await check(options, temp, undefined, dir);
        const physicalTemp = await fs.realpath(temp);
        for (const [file, text] of snapshots) {
            signal.throwIfAborted();
            const folder = path.join(temp, 'src', String(copies.size));
            const copy = path.join(folder, path.basename(file));
            await fs.mkdir(folder, { recursive: true });
            await fs.writeFile(copy, text, { mode: 0o600 });
            // MSBuild can resolve a symlink in the working directory before
            // evaluating Compile items, even for a logical project path.
            const physical = await fs.realpath(file);
            copies.set(file, copy);
            copies.set(physical, copy);
            originals.set(physical, file);
            originals.set(copy, file);
            originals.set(path.join(physicalTemp, path.relative(temp, copy)), file);
        }
        const overlay = path.join(temp, 'sources.json');
        await fs.writeFile(overlay, JSON.stringify(Object.fromEntries(copies)));
        const scope = options.discoveryScope;
        const discoveryScope = scope && { ...scope,
            paths: [scope.file, ...[...originals.keys()].filter(key => originals.get(key) === scope.file)] };
        const result = await check({ ...options, discoveryScope, onDiscovery: options.onDiscovery &&
            (row => options.onDiscovery({ ...row, file: originals.get(row.file) ?? row.file })) }, temp, overlay, dir);
        for (const file of result.inputs) {
            if (copies.has(file)) throw new Error('MSBuild kept a saved source during live checking. See DotNetProve output.');
        }
        result.inputs = new Set([...result.inputs].map(file => originals.get(file) ?? file));
        for (const method of [...result.methods, ...result.discoveries, ...result.coverage]) method.file = originals.get(method.file) ?? method.file;
        for (const at of bindingLocations(result.bindings)) at.file = originals.get(at.file) ?? at.file;
        for (const issue of result.issues) {
            for (const at of [issue, ...issue.trace ?? []]) at.file = originals.get(at.file) ?? at.file;
        }
        return result;
    } finally {
        await fs.rm(temp, { recursive: true, force: true, maxRetries: 3 });
    }
}

// Editor builds go into a private directory outside the project. Select
// the project's nearest policy explicitly, including when it has none.
async function projectTrustFile(directory, watch) {
    async function stat(file) {
        try { return await fs.stat(file); }
        catch (error) { if (error.code !== 'ENOENT') throw error; }
    }
    for (let dir = directory; ; dir = path.dirname(dir)) {
        const policy = path.join(dir, 'dotnet-prove.json');
        watch?.(policy);
        if ((await stat(policy))?.isFile()) return policy;
        if (path.dirname(dir) === dir || await stat(path.join(dir, '.git'))) return 'none';
    }
}

async function check({ project, extension, cache, signal, timeout, log, watchPolicy, restoreMissingAssets = true, proofCache = true, lineCoverage = false, fsharpPurity = false, inferContracts = false, suggest = false, discoveryScope, worker, onDiscovery, suggestBudget, suggestNullChecks = false },
    dir, overlay, stableDir = dir) {
    const start = performance.now();
    const cwd = path.dirname(project);
    if (restoreMissingAssets && !overlay) await restoreIfMissing(project, signal, log);
    const manifest = path.join(dir, 'outputs.txt');
    await fs.mkdir(dir, { recursive: true });
    await fs.writeFile(manifest, '');
    const properties = {
        Configuration: 'Release', ArtifactsPath: dir, NuGetInteractive: 'false',
        BuildInParallel: 'false', RunAnalyzers: 'false', DebugType: 'portable',
        DebugSymbols: 'true', GeneratePackageOnBuild: 'false', ZeroBuildsNative: 'false',
        BeforeMicrosoftNETSdkTargets: path.join(extension, 'DotNetProve.props'),
        CustomAfterMicrosoftCommonTargets: path.join(extension, 'DotNetProve.targets'),
        DotNetProveManifest: manifest
    };
    if (overlay) properties.DotNetProvePreview = overlay;
    let mode = 'standard';
    if (worker) {
        try {
            mode = await worker.build(project, extension, properties, signal, log);
        } catch (error) {
            signal.throwIfAborted();
            log('MSBuild worker unavailable, using dotnet build. ' + error.message);
            await fs.writeFile(manifest, '');
        }
    }
    if (mode === 'failed') throw new Error('Build failed. See DotNetProve output.');
    if (mode === 'standard') {
        const build = await run([
            'build', project, '--nologo', '--verbosity', 'quiet', '--tl:off', '-m:1', '-nr:false',
            ...Object.entries(properties).map(([key, value]) => '-p:' + key + '=' + value)
        ], cwd, signal, log);
        if (build.code !== 0) throw new Error('Build failed. See DotNetProve output.');
    }

    const inputs = new Set();
    const assemblies = new Map();
    const zero = new Map();
    const context = createHash('sha256');
    for (const line of (await fs.readFile(manifest, 'utf8')).split(/\r?\n/)) {
        if (!line) continue;
        if (line.startsWith('|')) {
            const [, kind, assembly, value, targets] = line.split('|');
            if (kind === 'zero') zero.set(assembly, { refDir: value, targets, refs: new Set() });
            if (kind === 'zero-ref') zero.get(assembly).refs.add(value);
            if (kind === 'zero-dotnet') zero.set(assembly, { dotnetDir: value, refs: new Set() });
            context.update(line.replaceAll(dir, stableDir) + '\n');
            continue;
        }
        const [file, target, framework, platform] = line.split('|');
        inputs.add(file);
        if (target && path.relative(project, file) === '') {
            if (assemblies.has(target)) throw new Error('Multiple builds wrote to ' + target + '. Use separate framework output paths.');
            assemblies.set(target, { framework, platform });
        }
    }
    if (!assemblies.size) throw new Error('MSBuild did not report a target assembly.');
    let fingerprint;
    // Keep one set of successful queries per assembly in workspace storage.
    // Custom Z3 wrappers can change behaviour independently of their file.
    if (proofCache && !process.env.Z3) {
        try {
            await fs.mkdir(cacheFolder(cache), { recursive: true });
            for (const file of inputs) {
                if (/\.(csproj|fsproj)$/i.test(file)) context.update(await fs.readFile(file));
            }
            fingerprint = context.digest('hex');
        } catch (error) {
            log('Proof cache unavailable — ' + error.message);
        }
    }
    const built = performance.now();
    let reused = 0, requests = 0;
    const issues = [];
    const coverage = [];
    const proofs = [];
    const methods = [];
    const bindings = [];
    const counts = {};
    const discoveries = [];
    const physical = await fs.realpath(cwd);
    const trustFile = await projectTrustFile(physical, watchPolicy);
    // Use the evaluated Compile items to identify shared files. Avoid
    // running any prover for projects which did not compile this source.
    const paths = discoveryScope && (discoveryScope.paths ?? [discoveryScope.file]);
    const unrelated = suggest && paths && !paths.some(file => inputs.has(file));
    const runs = unrelated ? [] : [...assemblies].flatMap(([file, target]) => proofRuns(file, zero.get(file), target.platform));
    for (const { assembly, args, targets, core, width, dotnetDir } of runs) {
        const runtime = targets && 'Zero ' + targets.join(', ');
        log('Checking ' + assembly + (runtime ? ' (' + runtime + (core ? ', ' + width + '-bit, ' + core : '') + ')' : ''));
        const key = createHash('sha256').update(path.resolve(stableDir, path.relative(dir, assembly)))
            .update(runtime ?? '').digest('hex');
        function discoveryRow(line) {
            if (!line.startsWith('PROVE_SUGGEST ')) return;
            const row = JSON.parse(line.slice('PROVE_SUGGEST '.length));
            if (row.file && row.line >= 1)
                return { ...row, file: path.resolve(cwd, row.file), line: row.line - 1, run: key };
        }
        const result = await run([
            path.join(extension, 'tool', 'DotNetProve.dll'), assembly, '--trust-file', trustFile,
            '--report', 'msbuild', '--timeout', String(timeout), ...(fsharpPurity ? ['--fsharp-purity'] : []),
            ...(suggest ? ['--suggest'] : inferContracts ? ['--infer'] : []),
            ...(suggest && suggestNullChecks ? ['--suggest-null-checks'] : []),
            ...(suggest && suggestBudget ? ['--suggest-budget', String(suggestBudget)] : []), ...args
        ], cwd, signal, output => {
            const visible = output.split(/\r?\n/).filter(line => !/^PROVE_(EDITOR|TRACE|REQUIRE|SUGGEST|COVERAGE|FAILURE)(?: |$)/.test(line));
            if (visible.length) log(visible.join('\n'));
        }, {
            DOTNETPROVE_EDITOR: '1',
            DOTNETPROVE_LINE_COVERAGE: lineCoverage && !suggest ? '1' : '',
            DOTNETPROVE_DISCOVERY_SCOPE: suggest && discoveryScope ? JSON.stringify({
                Files: paths, First: discoveryScope.start + 1, Last: discoveryScope.end + 1
            }) : '',
            DOTNETPROVE_SMALL_INPUTS: process.env.Z3 ? '0' : '1',
            DOTNETPROVE_ZERO_DOTNET_DIR: dotnetDir ?? '',
            DOTNETPROVE_ZERO_TARGETS: targets?.join(',') ?? '',
            ...(fingerprint && {
                DOTNETPROVE_CACHE_FILE: path.join(cacheFolder(cache), key + '.cache'),
                DOTNETPROVE_CACHE_CONTEXT: fingerprint
            })
        }, suggest && onDiscovery && runs.length === 1 ? line => {
            // Multi-target results need agreement from every build first.
            const row = discoveryRow(line);
            if (!row) return;
            if (physical !== cwd && !inputs.has(row.file))
                row.file = path.resolve(cwd, path.relative(physical, row.file));
            if (inputs.has(row.file)) onDiscovery(row);
        } : undefined);
        const stats = /^Proof cache: reused (\d+) of (\d+) solver requests\.$/m.exec(result.stderr);
        if (stats) {
            reused += Number(stats[1]);
            requests += Number(stats[2]);
        }
        const report = parseReport(result.output, project, proofs, key, methods, runtime ?? assemblies.get(assembly).framework, bindings, coverage);
        if (result.code !== 0 && !(result.code === 1 && report.length)) {
            throw new Error('Prover failed. See DotNetProve output.');
        }
        if (runtime) for (const issue of report) issue.runtime = runtime;
        issues.push(...report);
        if (suggest) {
            for (const line of result.stdout.split(/\r?\n/)) {
                const row = discoveryRow(line);
                if (row) discoveries.push(row);
            }
        }
        if (!suggest || /^(ok |FAIL )/m.test(result.stdout)) addCounts(counts, proofCounts(result.stdout));
    }
    // A compiler can resolve symlinks in a PDB path while the editor and
    // MSBuild retain them (e.g. /var -> /private/var on macOS).
    if (physical !== cwd) {
        for (const at of [...discoveries, ...methods, ...coverage, ...issues, ...issues.flatMap(issue => issue.trace ?? []), ...bindingLocations(bindings)]) {
            if (!at.file) continue;
            const logical = path.resolve(cwd, path.relative(physical, at.file));
            if (inputs.has(logical)) at.file = logical;
        }
    }
    const end = performance.now();
    const timing = { mode, buildMs: Math.round(built - start), proofMs: Math.round(end - built),
        totalMs: Math.round(end - start), reused, requests };
    log(`Build ${timing.buildMs} ms (${mode}), verification ${timing.proofMs} ms, total ${timing.totalMs} ms.`);
    return { inputs, issues, counts, timing, proofs, methods, bindings, discoveries, coverage, runCount: runs.length };
}

module.exports = { checkProject, parseReport, clearProofCache, projectTrustFile };
