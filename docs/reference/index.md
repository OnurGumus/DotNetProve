# Reference

Look up a command, annotation or library operation. For examples organized by
the problem you want to solve, [browse the guides](../how-to/index.md).

## Running DotNetProve

| Look up | Details |
| --- | --- |
| [Command line](../cli.md) | [Options](../cli.md#options), [assembly discovery](../cli.md#assembly-discovery) and [exit codes](../cli.md#exit-codes) |
| [CLI cookbook](../how-to/cli-cookbook.md) | Which options to use for a task, and how to [troubleshoot a result](../how-to/troubleshooting.md) |
| [Reports](reports.md#json-reports) | Status values, counterexamples and [build diagnostics](reports.md#build-diagnostics) |
| [Proof coverage](../cli.md#proof-coverage-and-crap) | Line and branch thresholds, CRAP scores, exclusions, baselines and [JSON fields](reports.md#coverage-fields) |
| [Mutation reports](reports.md#mutation-reports) | Results of testing [spec strength](../topics/spec-strength.md#checking-spec-strength-with-mutations) and [contract dependencies](../topics/spec-strength.md#which-guarantees-do-callers-need) |
| [MCP tools](../mcp.md#tools) | Project checks, temporary specs, rule discovery and [mutation checks](../mcp.md#mutation-checks) |
| [Agent skill](../agents/index.md) | Setup for [Codex](../agents/codex.md) and [Claude Code](../agents/claude-code.md), with [example prompts](../agents/prompts.md) |

## Annotations

| Look up | Details |
| --- | --- |
| [Which attribute to use](../specs.md#choose-a-check) | Every check, in C# and F# |
| Definitions | [C#](../../annotations/Prove.cs) and [F#](../../annotations/Prove.fs) |
| [Types and nullability](types-and-nullability.md) | [F# compiler and type rules](types-and-nullability.md#f-compiler-and-type-rules) and [nullable annotations](types-and-nullability.md#nullable-annotations) |

## Supported code

Start with the [overview](../support.md) if a check was skipped and you want to
know why.

| Look up | Details |
| --- | --- |
| [Objects and references](objects.md) | [Immutable data](objects.md#preserving-immutable-data-across-calls), [field writes](objects.md#inferring-field-writes-across-calls) and [borrowed results](objects.md#fresh-and-borrowed-results) |
| [Arrays and spans](arrays-and-spans.md) | Reads, writes, slices and allocation limits |
| [Lists, priority queues, dictionaries, maps and sets](collections.md) | Library methods and their limits |
| [Linked lists and trees](linked-structures.md) | Supported shapes and edits |
| [F# functions, options and patterns](fsharp.md) | Closures, computation expressions, active patterns and [opaque helpers](fsharp.md#opaque-deterministic-helpers) |
| [F# lists](fsharp-lists.md) | Folds, filters, [records in lists](fsharp-lists.md#mutable-records-in-lists) and induction |
| [Strings, floating point and decimal](text-and-numbers.md) | Comparison, substrings and rounding |
| [Concurrency](../concurrency.md#what-the-proof-covers) | Worker counts, [synchronization](../concurrency.md#supported-synchronization) and [async coverage](../concurrency.md#async-coverage) |
