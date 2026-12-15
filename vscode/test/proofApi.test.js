'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const { statSync } = require('node:fs');
const path = require('node:path');
const { WorkspaceIndex } = require('../workspace');
const { proofApi } = require('../proofApi');

function setup(ext = 'cs') {
    const file = path.resolve(__dirname, '../../annotations/Prove.' + ext);
    const project = path.join(path.dirname(file), 'Test.' + ext + 'proj');
    const index = new WorkspaceIndex();
    index.projects.add(project);
    index.directories.set(path.dirname(file), [project]);
    index.files.set(file, statSync(file));
    const proof = { method: 'A::Next(Int32)', width: 64, ok: false };
    const method = { file, line: 2, proof, target: 'net10.0', result: 'breaks its Ensures at A::Next when n = 2147483647' };
    const result = { versions: new Map(), methods: [method], issues: [{ file, proof, line: 5 }] };
    const results = new Map([[project, result]]);
    const options = { enabled: () => true, source: () => true, busy: () => false, dirty: () => false, index, results };
    return { options, api: proofApi(options), file, project, result, read: () => proofApi(options).getProofSnapshot({ fsPath: file }) };
}

test('reference is versioned and topics are closed', () => {
    const { api } = setup();
    assert.equal(api.apiVersion, 1);
    assert.match(api.getReference('contracts'), /Contract.Result<int>/);
    assert.match(api.getReference('annotations'), /NoAlloc/);
    assert.match(api.getReference('annotations'), /NoEscape/);
    assert.match(api.getReference('annotations'), /Pure/);
    assert.match(api.getReference('annotations'), /ConcurrentProve/);
    assert.match(api.getReference('annotations'), /Prove\.ConcurrentAsync/);
    assert.match(api.getReference('loops'), /Decreases/);
    assert.match(api.getReference('loops'), /mutual recursion/);
    assert.match(api.getReference('limits'), /Bounded/);
    assert.equal(api.getReference('__proto__'), undefined);
});

for (const ext of ['cs', 'fs']) test(ext + ' exposes only this file, detached from editor results, per target', () => {
    const { result, read } = setup(ext);
    const m = result.methods[0];
    result.methods.push({ ...m, file: '/unrelated.cs' },
        { ...m, proof: { ...m.proof, ok: true }, target: 'net9.0', result: 'proved' });
    const snapshot = read();
    assert.equal(snapshot.state, 'ready');
    assert.deepEqual(snapshot.methods.map(x => [x.line, x.status, x.target]), [[6, 'failed', 'net10.0'], [3, 'proved', 'net9.0']]);
    snapshot.methods[0].detail = 'changed';
    assert.match(read().methods[0].detail, /n = 2147483647/);
});

test('no stale, partial, unsupported or unsaved results escape', () => {
    const { options, api, read, file, result } = setup();
    assert.equal(api.getProofSnapshot({ fsPath: 'x.ts' }).state, 'unavailable');
    for (const [key, value] of [['busy', true], ['enabled', false], ['dirty', true], ['source', false]]) {
        const old = options[key];
        options[key] = () => value;
        assert.deepEqual(read().methods, []);
        options[key] = old;
    }
    result.versions.set('other.cs', 5);
    assert.equal(read().state, 'unavailable');
    result.versions.clear();
    options.index.files.set(file, { mtimeMs: 1 });
    assert.equal(read().state, 'unavailable');
    options.index.files.set(file, statSync(file));
    result.methods = [];
    assert.equal(read().state, 'none');
    delete result.methods;
    assert.equal(read().state, 'error');
    options.results.clear();
    assert.equal(read().state, 'pending');
});
