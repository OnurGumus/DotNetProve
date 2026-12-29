'use strict';

const { statSync } = require('node:fs');
const { proofKind } = require('./presentation');

// Shipped with the prover. No workspace text, document reads or network calls
// are involved in answering a reference question.
const reference = {
    overview: 'DotNetProve checks compiled C# and F# against System.Diagnostics.Contracts using Z3. '
        + 'Contract.Requires states a caller obligation. Contract.Ensures states a promise about the return value '
        + 'or state. Optional annotations support standalone specs, allocation checks and loop proofs.',
    contracts: [
        'Use System.Diagnostics.Contracts (using in C#, open in F#). Put contracts first in the method body.',
        'C# example for a nonnegative integer that leaves room to grow:',
        'static int Next(int n) { Contract.Requires(n >= 0 && n < int.MaxValue); Contract.Ensures(Contract.Result<int>() > n); return n + 1; }',
        'F# equivalent:',
        'let next (n: int) =',
        '    Contract.Requires(n >= 0 && n < System.Int32.MaxValue)',
        '    Contract.Ensures(Contract.Result<int>() > n)',
        '    n + 1',
        'At int.MaxValue the unchecked addition wraps. A narrower domain changes the API for every caller.',
        'Enable dotnetProve.inferContracts or run dotnet prove Specs.dll --infer for verified contract suggestions. '
            + 'Review each proposed Requires against the intended input domain. Suggestions leave the original proof result intact.',
        'Use Contract.OldValue in Ensures for entry state. Put Contract.Invariant in a method marked '
            + '[ContractInvariantMethod] in C# or [<ContractInvariantMethod>] in F#. Checked callers must meet Requires.',
        'The VS Code proof build sets CONTRACTS_FULL privately. No project edit needed. '
            + 'A separate CLI proof build must retain the contract calls. Ordinary builds may omit them.'
    ].join('\n'),
    annotations: [
        'Use [Throws(typeof(T))] or [<Throws(typeof<T>)>] to permit normal returns and exactly T. '
            + 'Repeat the attribute to allow other exception types.',
        'Use [MustThrow(typeof(T))] or [<MustThrow(typeof<T>)>] on a rejection spec. '
            + 'Every allowed input must throw exactly T. Limit inputs with a leading Prove.Assume.',
        'Use [NoThrow] or [<NoThrow>] to check for escaping exceptions on allowed inputs. '
            + 'A helper used by contract needs its own [NoThrow] promise.',
        'Use [NoOverflow] or [<NoOverflow>] to check integer arithmetic and narrowing casts for wraparound. '
            + 'This also checks intermediate values in unchecked builds.',
        'Use [EquivalentTo(nameof(Reference))] or [<EquivalentTo(nameof reference)>] to compare pure static integer functions '
            + 'in the same type or module on all inputs allowed by the annotated function.',
        'Use [Deterministic] or [<Deterministic>] to check purity and equal results for equal arguments. '
            + 'Mutable static fields may change between calls. Each supported clock or generator read can vary within a call. '
            + 'A successful Random.Shared.Next draw violates purity even if discarded.',
        'A helper marked [<OpaqueDeterministic>] is excluded from the F# purity convention. '
            + 'Callers assume purity, normal return and repeatable results. Add [<Pure>] to check the helper for writes.',
        'Use the optional definitions in annotations/Prove.cs or annotations/Prove.fs from DotNetProve '
            + 'when the project lacks them. Compile Prove.fs first. Keep Prove in the global namespace.',
        'A [Prove] static bool method or [<Prove>] F# function returning bool must hold for all allowed inputs. '
            + 'Prove.Assume restricts those inputs. [ProveFails] is a negative test that expects a failure.',
        'Use [ConcurrentProve] or [<ConcurrentProve>] on a static Boolean spec with optional int or bool inputs. '
            + 'Place Prove.Assume calls at entry. Call Prove.Concurrent once for synchronous workers or '
            + 'Prove.ConcurrentAsync once for task workers. Keep the spec synchronous. Task.Yield suspends '
            + 'and resumes with saved locals. Checks all allowed inputs '
            + 'and interleavings of two to four workers under sequential consistency, including monitor deadlocks and int Interlocked updates.',
        'Use System.Diagnostics.Contracts.PureAttribute ([Pure] in C#, [<Pure>] in F#) to check for writes to pre-existing state. '
            + 'New objects can be initialized. The optional dotnetProve.fsharpPurity setting checks eligible F# functions automatically.',
        'Use [NoAlloc] or [<NoAlloc>] on a method or constructor to check for reachable allocations. '
            + 'A helper used by contract needs its own allocation promise. Inspect the call chain in Problems.',
        'Use [NoEscape] or [<NoEscape>] to check ZeroCSharp object scopes for escaping references and use after disposal. '
            + 'Use a direct using or use binding. CopyOut can preserve a string if the previous allocator outlives the scope. '
            + 'This experimental check covers normal execution only.',
        'Array inputs may alias. Use [SeparateInputs] only when callers really guarantee separation.'
    ].join('\n'),
    loops: [
        'At the start of a loop body put Prove.Invariant facts followed by Prove.Decreases(measure). '
            + 'Show the facts initially and after each iteration, and a strictly decreasing nonnegative measure.',
        'For direct or mutual recursion put Prove.Decreases in the contract block. Every call in the cycle '
            + 'must decrease the measure and keep it nonnegative. For a recursive F# function with a contract '
            + 'and one immutable list parameter the prover can use the list length automatically.',
        'Contract.ForAll(lo, hi, i => predicate) and Contract.Exists use an exclusive upper bound. '
            + 'Use a read-only lambda, e.g. Contract.ForAll(0, i, k => a[k] == 0).',
        'Prove.Modifies(a, lo, hi) permits writes in [lo, hi). In a loop place it between Invariant and Decreases. '
            + 'Prove.ReadOnly(a) declares an empty range. Other declared ranges still permit writes. '
            + 'Prove.LengthBetween and Prove.AllBetween take inclusive bounds on integer array length and elements. '
            + 'Prove.EnsuresPermutation(a) checks that a byte array preserves every element count.'
    ].join('\n'),
    limits: [
        'Only checked contracts and specs are covered, subject to their assumptions and the compiled target. '
            + 'A proved callee does not show that an arbitrary caller meets Requires. Check callers too.',
        'Integers model overflow at their actual width. Numeric arrays and spans, records, unions and selected '
            + 'collection operations are supported. General interface dispatch and arbitrary library calls may skip.',
        'On .NET, ordinary catch handlers can handle modeled exceptions. Custom filters and finally blocks may skip. '
            + 'Native Zero does not run ordinary catch handlers. Check Catch.Run or directly await Catch.RunAsync in a Boolean task spec. '
            + 'Zero can inspect a returned Task.FromCanceled. Awaiting it throws TaskCanceledException. '
            + 'Fixed tokens are supported. Live cancellation sources remain unresolved. '
            + 'WebAssembly cannot suspend. Recovering throws requires support from both the core library and the host.',
        'Bounded applies only up to the reported length. Expected is an expected test outcome. '
            + 'Skipped, solver unknown, timeout, missing results and check errors establish no proof.',
        'A counterexample under a loop invariant may indicate a missing invariant. Inspect the symbolic path '
            + 'and assumptions before concluding it is a reachable runtime input.'
    ].join('\n')
};

// Version 1 exposes only completed, saved builds. During an edit, the old
// result can still be visible to the editor until its next debounced scan.
function proofApi({ enabled, source, busy, index, results, dirty }) {
    function getProofSnapshot(uri) {
        const empty = state => ({ state, methods: [] });
        if (!enabled() || !source(uri) || !/\.[cf]s$/i.test(uri.fsPath)) return empty('unavailable');
        const file = uri.fsPath;
        if (busy()) return empty('pending');
        const projects = [...index.projects].filter(p => index.owners(file).includes(p) || index.inputs.get(p)?.has(file));
        if (!projects.length) return empty('none');
        const saved = index.files.get(file);
        const stat = statSync(file, { throwIfNoEntry: false });
        if (!stat || saved?.mtimeMs !== stat.mtimeMs || saved.size !== stat.size) return empty('unavailable');
        const methods = [];
        for (const project of projects) {
            const result = results.get(project);
            if (!result) return empty('pending');
            if (!result.methods) return empty('error');
            if (result.versions.size || dirty(project)) return empty('unavailable');
            const lines = new Map();
            for (const issue of result.issues) {
                if (issue.file === file && !lines.has(issue.proof))
                    lines.set(issue.proof, issue.violation?.range.line ?? issue.line);
            }
            for (const method of result.methods) {
                if (method.file !== file) continue;
                const { proof, target, line, result: detail } = method;
                methods.push({
                    project, target, width: proof.width, method: proof.method,
                    line: (lines.get(proof) ?? line) + 1, status: proofKind(proof, detail), detail
                });
            }
        }
        return { state: methods.length ? 'ready' : 'none', methods };
    }
    return Object.freeze({
        apiVersion: 1,
        get enabled() { return enabled(); },
        getReference: topic => Object.hasOwn(reference, topic) ? reference[topic] : undefined,
        getProofSnapshot
    });
}

module.exports = { proofApi };
