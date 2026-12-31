# Release notes

## 0.1.48

- Bundle [DotNetProve 0.1.33](https://github.com/OnurGumus/DotNetProve/releases/tag/v0.1.33), its MCP server and agent skill.
- Find calls that rely on a missing or ambiguous library overload. A matching signature in another assembly can no longer supply the contract.
- Check F# map lookups after copying a map between generic records. The verifier preserves nullable values and tracks replacements separately.
- Check the contents of computed strings when indexing F# lists built with `yield!`.
- Test bitwise contracts by swapping AND and OR or replacing XOR with OR. See coverage for helpers expanded to check a postcondition.

## 0.1.47

- Bundle [DotNetProve 0.1.32](https://github.com/OnurGumus/DotNetProve/releases/tag/v0.1.32), its MCP server and agent skill.
- Check repeated Base64Url encodings after splitting a token and find length errors in text converted with `ToUpperInvariant`.
- Try specs before comparing mutated methods. Body edits share the time budget so later edits still get a turn. Check null substitutions and four-field F# validation blocks within the default solver memory limit.
- Reuse floating-point branch conditions when a method returns a struct tuple or record.

## 0.1.46

- Bundle [DotNetProve 0.1.31](https://github.com/OnurGumus/DotNetProve/releases/tag/v0.1.31), its MCP server and agent skill.
- Hover over a line or branch to see when a coverage query ran out of time. The status bar explains unresolved branches without a source location.
- Follow proof coverage through loop invariants and expanded F# predicates, including the path up to the first match in `Seq.exists`.
- Compare computed strings by content and check UTF-8, Base64Url and URI escaping round trips. Use wrapped IDs as F# map keys and look up records by key.

## 0.1.45

- Bundle [DotNetProve 0.1.30](https://github.com/OnurGumus/DotNetProve/releases/tag/v0.1.30), its MCP server and agent skill.
- Check floating-point sign bits and bounded casts inside short-circuit scans.
- Find more counterexamples in text validation and date comparisons. The bundled MCP server reports conditional and bounded line counts separately.

## 0.1.44

- Bundle [DotNetProve 0.1.29](https://github.com/OnurGumus/DotNetProve/releases/tag/v0.1.29), its MCP server and the updated agent skill.
- Run **DotNetProve: Toggle Proof Coverage** to see which C# and F# lines have proof evidence. Hover over a line for the checks that reached it. See line and branch counts in the status bar.
- Follow coverage across awaits and through ownership and lifetime checks. Amber marks partial coverage or results that depend on bounds or assumptions.
- Request `lineCoverage: true` on `prove_project` or `prove_temporary`. Use the new `suggest_proof_targets` MCP tool to rank uncovered branches and surviving mutations.
- Approve external contracts in `dotnet-prove.json`. The extension rechecks projects when the policy changes. Hover over CodeLens to inspect accepted assumptions.
- Check Base64Url validation and single-character splits. Mutation checks cover more switches, dates, Unicode text and F# list operations.

## 0.1.43

- Bundle [DotNetProve 0.1.28](https://github.com/OnurGumus/DotNetProve/releases/tag/v0.1.28), its MCP server and the updated agent skill.
- Look for `PROVE013` when an F# postcondition passes but a result case is unreachable. A parser that rejects every input can now warn that it never returns `Ok`.
- Check F# list projections, captured record predicates and reused locals in postconditions. Compare short immutable lists in deterministic results.
- Show undecided solver checks as warnings and distinguish them from counterexamples. Reuse string constraints for small validation forms.
- Check potential regex counterexamples against real replacements and offset parses. Inspect the full timestamp in a failing record field.
- Reduce solver time for contracts over several parsed text fields, including dates normalized with `Regex.Replace`.
- Check first and last matches in spans, Gregorian calendar dates, scalar array segments, string list inputs and loops with short-circuit alternatives.
- Navigate from an exit invariant failure or a false return to the method that produced it. Resolve mapped PDB paths when local checksums match.
- Check leading argument guards, switches in loops and postconditions, and simple unconditional loops. Inspect hints about weak helper contracts.
- Check fixed-size stack buffers, basic integer vector operations, Zero span searches, constant enum arrays and F# native integer predicates on .NET 11.
- Run independent body mutations with `--jobs`. Follow nested generic predicates with `--strengthen-contracts` and inspect the notes when no changes were tested.

## 0.1.42

- Bundle [DotNetProve 0.1.27](https://github.com/OnurGumus/DotNetProve/releases/tag/v0.1.27), its MCP server and the updated agent skill.
- Check F# matches that reuse a contract temporary. Mutation reports cover field and argument swaps, sequence predicates and lambda bodies. Contract omissions identify trusted dependencies.
- Run `--strengthen-contracts` to find stronger postconditions that already hold. Each suggestion is checked separately.
- Use `--mutate` with named contract predicates and direct static helpers in the same assembly. A failing spec can still detect an edit when the result comparison is inconclusive.
- Check UTF-8 and Base64Url length bounds, escaped URI segments, literal regex replacements and JSON camel case names.
- Check tuple return contracts and list maps over text records. Unrelated duplicate package types no longer block union checks.
- Check F# result tuples containing options or records and follow calls through injected clocks. Clock checks report the assumptions they use.
- Check more F# module initializers, text scans and record proofs in projects that reference generic casts.
- Find repeated helper expansions in timeout messages and the JSON profile. Use `DotNetProveArguments` for simple verifier switches in MSBuild.

## 0.1.41

- Bundle [DotNetProve 0.1.26](https://github.com/OnurGumus/DotNetProve/releases/tag/v0.1.26), its MCP server and the updated agent skill.
- Check F# `Result` postconditions with tuples, fieldless unions and optional fieldless unions. Identify unsupported calls inside sequence predicates.
- Check constant spans, UTF-8 literals, checked integer conversions and `BitConverter.ToInt32`. Follow native-width atomic exchanges and volatile reads and writes.
- Keep loop proofs in separate files and explore the [75 paired C# and F# examples](https://github.com/OnurGumus/DotNetProve/blob/v0.1.26/docs/leetcode/study-plan.md). The study plan lists 71 automated proofs, two proofs with a written step and two exhaustive runtime checks.

## 0.1.40

- Bundle [DotNetProve 0.1.24](https://github.com/OnurGumus/DotNetProve/tree/v0.1.24), its MCP server and the updated agent skill.
- Explore all [75 LeetCode problems](https://github.com/OnurGumus/DotNetProve/blob/v0.1.24/docs/leetcode/study-plan.md) in C# and F#. The study plan distinguishes 44 complete proofs from 31 partial checks.
- Check which node a binary search tree lookup returns. Specify how a linked list removes its middle node or groups odd and even positions while preserving their order.
- Use a read-only array scan in a loop invariant to check ranks when values repeat.

## 0.1.39

- Bundle [DotNetProve 0.1.23](https://github.com/OnurGumus/DotNetProve/tree/v0.1.23), its MCP server and the updated agent skill.
- Follow [27 LeetCode proofs](https://github.com/OnurGumus/DotNetProve/blob/v0.1.23/docs/leetcode/index.md) in C# and F#. See where the prover infers loop bounds and progress, and when to supply an invariant.
- Specify how a tree rearranges its children. Count selected grid cells in connected groups using either shared sides or shared sides and corners.
- Check more F# list and array operations, including group sizes, copies, record updates and which references a result retains.
- Check caller preconditions alongside ownership checks and follow calls through supported nested `finally` blocks.

## 0.1.38

- Bundle [DotNetProve 0.1.22](https://github.com/OnurGumus/DotNetProve/tree/v0.1.22), its MCP server and the updated agent skill.
- Catch empty inputs to minimum, maximum and average operations in C# and F#. Check that a guard prevents the exception.
- Check more F# validation rules involving record fields in `Result`, map counts, Unicode runes and `DateTimeOffset`.
- Follow Zero exception handlers and see which native cleanup assumptions a proof depends on. Check direct delay awaits inside temporary scopes with `NoEscape`.
- Discover projects that use only ownership markers, including `OwnedElements` and borrowed return values.
- Check direct `[BorrowedMut] ref` and `[Borrowed] in` calls on arrays and objects. Detect stale views and missing replacements, including when a helper copies a primitive array and returns it to the pool. `Array.Copy` recognizes primitive arrays returned by helpers and skips uncertain replacements through `ref object`.
- Name the missing assembly and suggest `--ref` when the checker cannot load an ownership parameter type.
- Check `[BorrowedReceiver]` on interface and virtual methods, including getters. Reports list the implementations checked. A missing base assembly that could hide an override leaves the check open. A caller using `[AssumeBorrowedReceiver]` gets a conditional proof, and unmatched overloads produce `PROVE012`.

## 0.1.37

- Bundle [DotNetProve 0.1.21](https://github.com/OnurGumus/DotNetProve/tree/v0.1.21), its MCP server and the updated agent skill.
- Compare dates and rounded minutes using tick counts divided by a shared constant.
- Check more F# validation code that combines null checks, pattern matching and interpolated strings.
- Follow async record checks across awaits and warn when a trusted contract names a method that cannot be matched.

## 0.1.36

- Bundle [DotNetProve 0.1.20](https://github.com/OnurGumus/DotNetProve/tree/v0.1.20), its MCP server and the updated agent skill.
- Track queue counts and loop state across supported awaits in C# and F#.
- Check nullable values and nested F# Result payloads, including strings that must stay non-null.
- Distinguish a concrete counterexample from a check that ran out of steps.

## 0.1.35

- Bundle [DotNetProve 0.1.19](https://github.com/OnurGumus/DotNetProve/tree/v0.1.19), its MCP server and the updated agent skill.
- See which opaque helpers a conditional proof relies on in CodeLens, including helpers called indirectly.
- See when a method’s contract proved even though the determinism check was skipped. Callers can still use that contract.
- Check calls across direct awaits in more classes, including those with queue, dictionary or client fields. The report identifies collection calls that must return normally.
- Catch null writes in synchronous helpers and stale checks after dictionary updates. Awaited results can refer to objects passed to the call.

## 0.1.34

- Bundle [DotNetProve 0.1.18](https://github.com/OnurGumus/DotNetProve/tree/v0.1.18), its MCP server and the updated agent skill.
- Pass project-specific MSBuild properties to saved project and mutation checks through MCP. Read `buildWarnings` to catch a missing `CONTRACTS_FULL` symbol.
- See why a mutation check found no matching contracts and which direct callers went unchecked, including async callers.
- Check `Pure` methods that call explicitly opaque helpers. Reports identify the assumption even when a write breaks the purity guarantee.

## 0.1.33

- Bundle [DotNetProve 0.1.17](https://github.com/OnurGumus/DotNetProve/tree/v0.1.17), its MCP server and the updated agent skill.
- Check call-site preconditions across supported direct awaits in C# and F# tasks. The checks cover normal resumptions. Faults, cancellation and termination remain open.
- Use `AssumeContract` for supported instance methods, closed generic calls and awaited results. Proofs that rely on these contracts remain conditional.
- Track numeric references, pooled arrays and ownership through `using` and `finally`. The checker can flag a read after returning an array to its pool.
- Check more string, Unicode, `Guid`, `DateTime` and `TimeSpan` operations. The prover also recognizes more F# union comparisons in postconditions.
- Test guarantees on records and other supported types. Mutation reports account for aliases and identify opaque helpers. Both CLI mutation modes accept `--budget <ms>`.

## 0.1.32

- Bundle [DotNetProve 0.1.15](https://github.com/OnurGumus/DotNetProve/tree/v0.1.15), its MCP server and the updated agent skill.
- Get `Reachable` answers much sooner when a workflow step calls an `OpaqueDeterministic` helper. A four-command history that ran for more than 90 seconds now takes under 20.
- Read shorter counterexamples. Workflow histories now prefer small numbers, small timestamps and short strings.
- Limit a whole command-line run with `--budget <ms>`. Results also appear as they finish, and Ctrl+C keeps the finished ones.
- Check `NoEscape` methods that open a reader, command or file with `using`. A data reader class of your own is no longer trusted, so [some methods that passed are now skipped](https://onurgumus.github.io/DotNetProve/topics/arena-lifetimes.html).
- Reconnect the MCP server when it asks you to. After a tool update, the old server now says so instead of failing with a missing file.

## 0.1.31

- Bundle [DotNetProve 0.1.14](https://github.com/OnurGumus/DotNetProve/tree/v0.1.14), its MCP server and the updated agent skill.
- See which results are conditional. A proof that relies on an `Assume` inside a helper now [names that assumption](https://onurgumus.github.io/DotNetProve/topics/assumptions.html). A helper's `Requires` that F# copies into a caller is checked there instead of being trusted.
- Describe code the prover can't read with [`AssumeContract`](https://onurgumus.github.io/DotNetProve/topics/trusted-contracts.html). Specs that call it use your `Requires` and `Ensures`, and the result says so.
- Use `OpaqueDeterministic` on helpers with several arguments and with numbers, enums, `bool` or `char`. Name one from a `StateMachine` or `Reachable` spec too.
- Get a `Reachable` witness when the same commands reach the goal for every result of such a helper.
- Call unannotated `scoped` span helpers from ownership checks. The prover works out which arguments need exclusive access.
- Keep finished results when an MCP check runs out of time.

## 0.1.30

- Bundle [DotNetProve 0.1.13](https://github.com/OnurGumus/DotNetProve/tree/v0.1.13), its MCP server and the updated agent skill.
- Check [F# song selection and playlist playback](https://github.com/OnurGumus/DotNetProve/blob/v0.1.13/tests/radio/Radio.fs) with optional timestamps, string maps, partial active patterns and a bounded list.
- Ask whether a state is `Reachable` and read the command history that gets there. Use `mutate_project` to see which workflow rules catch a changed guard.
- Mark deterministic string helpers with `OpaqueDeterministic` and see which results depend on that assumption. Discovery now explains why a method yielded no suggestions.

## 0.1.29

- Bundle [DotNetProve 0.1.12](https://github.com/OnurGumus/DotNetProve/tree/v0.1.12), its MCP server and the updated agent skill.
- Check [C# 15 union workflows](https://github.com/OnurGumus/DotNetProve/blob/v0.1.12/tests/histories-data-csharp/Unions.cs) with `StateMachine`. Counterexamples can include default commands and boxed struct cases.
- Use `NoEscape` on [directly awaited Zero request helpers](https://github.com/OnurGumus/DotNetProve/blob/v0.1.12/docs/specs.md#directly-awaited-zero-request-helpers) in C# and F#. Catch dropped tasks, deferred waits and references saved to static fields after suspension.

## 0.1.28

- Bundle [DotNetProve 0.1.11](https://github.com/OnurGumus/DotNetProve/tree/v0.1.11), its MCP server and the updated agent skill.
- Check [Zero temporary scopes](https://github.com/OnurGumus/DotNetProve/blob/v0.1.11/docs/specs.md#temporary-scopes-in-zerocsharp) with `NoEscape` in C# and F#. Catch references saved in static fields or used after disposal.
- Combine `NoEscape` with `CheckOwnership` to catch use after a move in supported F# `temporary { ... }` callbacks.

## 0.1.27

- Bundle [DotNetProve 0.1.10](https://github.com/OnurGumus/DotNetProve/tree/v0.1.10), its MCP server and the updated agent skill.
- Check F# folds and list pipelines that use composition, partial application and captured values. DotNetProve can infer when supported callbacks are read-only.
- Check where `List.tryFind`, `List.exists` and `List.forall` stop, including cases where evaluating the next element would throw.
- Fix a crash when F# `Choice` equality needs a record identity that the model cannot recover. The comparison now reports a skipped check.
- Run and prove five [C# algorithm examples with ZeroCSharp](https://github.com/OnurGumus/DotNetProve/tree/v0.1.10/examples/algorithms#zero-c).

## 0.1.26

- Bundle [DotNetProve 0.1.9](https://github.com/OnurGumus/DotNetProve/tree/v0.1.9) and its MCP server. The agent skill now starts with API contracts, caller obligations and ownership examples in C# and F#.
- Try [18 C# algorithms](https://github.com/OnurGumus/DotNetProve/tree/v0.1.9/examples/algorithms) with separate specs. Check supported dictionary scans, array merges, linked lists, trees, grids and tries without adding proof markers to the implementations.
- Verify F# active patterns and nested `Choice` values. Counterexamples identify shared payloads so you can replay a failing workflow.
- Check for stale borrows of spans and collections in supported ZeroCSharp programs.

## 0.1.25

- Bundle [DotNetProve 0.1.8](https://github.com/OnurGumus/DotNetProve/tree/v0.1.8), its MCP server and the updated agent skill.
- Check workflow rules over F# union and C# record payloads, including guarded transitions. Inspect inferred bounds and replay command histories with shared references.
- Try the experimental ownership checks for use after a move and stale borrows of spans and collections.
- Detect projects with standalone `StateMachine` or `CheckOwnership` attributes.

## 0.1.24

- Bundle [DotNetProve 0.1.7](https://github.com/OnurGumus/DotNetProve/tree/v0.1.7), its MCP server and the updated agent skill. Use `mutate_project` to check whether a spec catches a wrong boundary and `mutate_contracts` to check which guarantees callers need.
- Check which exceptions can escape C# and F# methods with `NoThrow`, `Throws` and `MustThrow`. Review suggested exception contracts in the editor.
- Check exact F# list filters, decimal totals, F# sets and C# HashSet operations. Inspect short lists of records and union cases in counterexamples.
- See source expressions with counterexample values in C# and F# proof details, including Zero targets.
- Generate an optional xUnit and Unquote regression test from a failing managed F# Boolean spec.

## 0.1.23

- Use the bundled `dotnet-prove` chat skill and MCP server in trusted workspaces on supported VS Code versions. Check existing projects, try temporary C# and F# specs and discover workflow rules.
- Bundle [DotNetProve 0.1.6](https://github.com/OnurGumus/DotNetProve/tree/v0.1.6) with decision tables, command histories and experimental checks for races and deadlocks.
- Press **Ctrl+.** or **Cmd+.** to suggest contracts for a method, function, F# module or file. Select guarantees and review the verified diff before applying an unsaved edit.
- Run **DotNetProve: Discover Contracts** on C# and F# projects. Review input bounds, relationships between parameters, result guarantees and attributes. Verify edits privately before applying them to an unsaved document.
- Copy unverified hints separately. Discovery respects nullable annotations and omits standalone null checks by default. Use `dotnetProve.suggestNullChecks` to include them and `dotnetProve.suggestBudget` to limit time per method.

## 0.1.22

- Enable `dotnetProve.inferContracts` to see verified preconditions and postconditions and preview Quick Fixes in C# and F#.
- Check intermediate integer overflow with `NoOverflow`, compare implementations with `EquivalentTo` and check mutable field dependencies with `Deterministic`.
- Report contradictory preconditions, redundant assumptions and unreachable assertions.
- Reuse isolated Z3 workers across proofs.

## 0.1.21

- Discover C# and F# projects that use only `[NoEscape]` or `[<NoEscape>]`.
- Report possible escapes from ZeroCSharp arena object scopes and reads after disposal, including through supported helper calls.
- Bundle the experimental lifetime checker from [DotNetProve 0.1.3](https://github.com/OnurGumus/DotNetProve/tree/v0.1.3).

## 0.1.20

- Check native integers at the width selected by each .NET target. This fixes an incorrect proof for x86 projects checked on a 64-bit host.
- Discover projects that use only Contract.EndContractBlock, Prove.Modifies or Prove.EnsuresPermutation.
- Verify array tuple swaps inside annotated loops and speed up proofs with several quantified array conditions, including recursive QuickSort.
- Keep purity checks conservative when a helper can print as well as update a fresh array. Preserve allocation diagnostics inside helpers and honor leading assumptions.
- Bundle the verifier from [DotNetProve CLI 0.1.2](https://github.com/OnurGumus/DotNetProve/tree/v0.1.2) with editor diagnostics, explanations and caching.

## 0.1.18

- Recognize standard .NET argument guards as preconditions in C# and F# projects. Check callers without adding contract attributes to the library.
- Use the prover from DotNetProve 0.1.1 (fa0f761). Guards inside callbacks are checked when the callback runs. Explicit contracts can still describe additional requirements.

## 0.1.17

- Update the bundled prover to the source revision used by DotNetProve 0.1.0 on NuGet (2736510). This improves checks for constant array initializers, loop conditions in debug builds and nested LINQ predicates.
- Verify `[Pure]` in C# and `[<Pure>]` in F#, with call chains for writes inside helpers.
- Enable `dotnetProve.fsharpPurity` to check eligible F# functions without adding annotations.

## 0.1.16

- Update the bundled prover to DotNetProve main at b15f3f8, including mutual recursion, F# list induction and improved allocation and integer conversion checks.
- Share the built-in contract reference and saved, per-file proof outcomes through a read-only API for optional integrations such as Guide Coding.

## 0.1.15

- Remove recursive VS Code search requests from startup and periodic checks. DotNetProve now reads up to two directories at a time.
- Skip nested `.claude`, `.codex` and `.worktrees` directories during scans and file changes. Open a worktree directly to check it.
- For folders with no .NET files at the top level, open a C# or F# file or run **DotNetProve: Check Workspace** to start checking.

## 0.1.14

- Hover over a C# or F# call to see the called method's preconditions, postconditions and latest proof status for each target.
- A failed precondition now highlights a simple argument or the called method and links to the exact Requires clause when debug symbols identify it.
- Both features reuse background results. Turn off `dotnetProve.contractHover` to keep just the diagnostics.

## 0.1.13

- Click a failed CodeLens to see how the failing input reaches the contract. The method output can show branch destinations, local values, integer overflow, the return value and the failed comparison.
- Explanations reuse the solver model for the displayed input, including for unsaved changes and smaller counterexamples. Clicking runs no application code or extra proof.

## 0.1.12

- Click a CodeLens above a C# or F# method to inspect its proof results, including the target, native integer width and verification time. Zero C# projects use the same view.
- See counterexamples, skipped checks, undecided results and span bounds at a glance. Multiple targets share one lens, with failures shown first.
- Turn off `dotnetProve.codeLens` to hide method statuses while keeping checks and squiggles.

## 0.1.11

- Offer the verified overflow Quick Fix when comments or blank lines separate the precondition and postcondition. Preserve the comments when applying the edit.
- Open Quick Fix anywhere on the failing `Contract.Ensures` line in C# or F#, including inside the expression.

## 0.1.10

- Follow indirect `NoAlloc` violations from the marked method to the allocation. Hover for the call chain and expand the problem to jump to each call site.
- Use Quick Fix on simple C# and F# integer overflow failures to strengthen an existing precondition. DotNetProve checks the proposed edit on every project target before offering it. The edit changes which inputs callers may pass.

## 0.1.9

- Check ZeroCSharp.Sdk apps and libraries with the SDK's zerocore and target-specific native integer width. Hover over a diagnostic to see which targets it affects.
- Discover C# and F# projects that use `NoAlloc` and show allocation violations on the source line. Live checking works for unsaved edits.
- Keep native and .NET proofs separate in projects that build for both. Background checks skip native compilation and linking.

## 0.1.8

- Check unsaved C# and F# edits after a 1.5 second pause. Typing, pasting or applying workspace edits restarts the timer. Turn off `dotnetProve.liveChecking` for save-only checking, or adjust `dotnetProve.liveDelay`.
- Show smaller integer counterexamples when Z3 confirms that the same contract still fails. Overflow failures keep their boundary inputs when needed.
- Update the bundled prover to include the repository's merged support for additional F# invariants, loops and collections.

## 0.1.7

- Repeat checks reuse one MSBuild process for the active project. It exits after 60 seconds idle. Set `dotnetProve.warmBuild` to `false` to use a separate build each time.
- Prioritize the active project even when editing a linked source file. Hover over **Prove** to see whether MSBuild was reused.
- Checking still starts after a save, including VS Code Auto Save.

## 0.1.6

- Reuse successful solver answers across saves and restarts. Each check analyzes the current assemblies and their contracts before consulting the workspace cache.
- Cancel obsolete checks as soon as a relevant file changes on disk.
- Hover over **Prove** for build time, verification time and solver reuse. Run **DotNetProve: Clear Proof Cache** to start fresh.

## 0.1.5

- See a failing input beside the affected line. Turn off `dotnetProve.inlineCounterexamples` to keep only squiggles and Problems.
- Common skipped proofs now explain what stopped verification. Undecided proofs appear as warnings.
- The **Prove** status bar item summarizes proof results across saved projects. Click it for the complete report.

## 0.1.4

- Contract folding now starts on the first contract line. The arrow on the function header folds the entire function, even while its contracts are folded.

## 0.1.3

- Fixed a skipped F# proof when a function prints a literal or a single integer using `printf` or `printfn`. A failing postcondition now stays on `Contract.Ensures` after adding those log lines.

## 0.1.2

- Added **DotNetProve: Toggle Contract Folding** to the editor toolbar and Command Palette. Fold C# and F# preconditions and postconditions while checks continue.
- Restore missing project assets before checking a fresh C# or F# project so the editor can resolve framework references.
- Added `dotnetProve.restoreMissingAssets` for workspaces that manage their own restore.

## 0.1.1

- Added the DotNetProve icon and a quick start for C# and F#.
- Documented how to read a counterexample, adjust background checks and troubleshoot missing diagnostics.
- Kept the same prover, solver and checking behavior as 0.1.0.

## 0.1.0

- Added automatic checks for saved C# and F# projects, inline diagnostics and counterexamples.
- Bundled DotNetProve and Z3 for Windows, Linux and macOS on x64 and Arm64.
