'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const { contractRanges } = require('../folding');

test('C# keeps the brace for function folding and leaves single-line contracts visible', () => {
    const source = `int Next(int n)
{
    Contract.Requires(n >= 0);
    // Counterexample: n = 2147483647

    Contract.Ensures(
        Contract.Result<int>() > n);
    Contract.Assert(n >= 0);
    return n + 1;
}
int Other(int n) {
    Contract.Requires<ArgumentException>(Valid(n), "expected )");
    return n;
}`;
    assert.deepEqual(contractRanges(source.replaceAll('\n', '\r\n'), false),
        [{ start: 2, end: 6 }]);
});

test('F# handles nested calls, strings, multiline conditions and comments', () => {
    const source = `let next n =
    Contract.Requires (n >= 0) // )
    (* skip this
       ) *)
    Contract.Ensures(
        Contract.Result<int>() > n, "expected (")
    n + 1
let other n =
    System.Diagnostics.Contracts.Contract.Requires(n > 0)
    n`;
    assert.deepEqual(contractRanges(source, true), [{ start: 1, end: 5 }]);
});

test('independent groups start on the first contract, even at the top of a file', () => {
    const source = `Contract.Requires(x > 0);
Contract.Requires(x < 10);
Work();
Contract.Ensures(
    x > 0);
return x;`;
    assert.deepEqual(contractRanges(source, false), [{ start: 0, end: 1 }, { start: 3, end: 4 }]);
});

test('ignores strings, commented calls, unrelated contracts, mixed statements and unfinished code', () => {
    assert.deepEqual(contractRanges(`{
// Contract.Requires(false);
/*
Contract.Requires(false);
*/
var s = @"
Contract.Ensures(false);
";
Contract.Ensures(true); return x;
Contract.Invariant(false);
Contract.Requires(
    x > 0;`, false), []);
    assert.deepEqual(contractRanges(`let s = """
Contract.Ensures(false)
"""
(*
Contract.Requires(false)
*)
let f n = Contract.Requires(n > 0); n`, true), []);
});
