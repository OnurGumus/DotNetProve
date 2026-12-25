# Exception contracts and cancellation

For [typed exception checks](https://onurgumus.github.io/DotNetProve/topics/exceptions.html#allowing-specific-exceptions), test guards even when they precede `Ensures`. Postconditions must be safe to evaluate on normal returns. Check object invariants on escaping throws and count modeled exception creation under `NoAlloc` even when caught.

For [.NET exception handlers](https://onurgumus.github.io/DotNetProve/topics/exceptions.html#catching-exceptions), check which exceptions escape after C# `catch` or F# `with` runs. Test the fallback result separately. A handler can catch a subclass and rethrow its original type. Custom filters and `finally` remain unresolved.

## Zero and cancellation

For [generated Zero handlers](https://onurgumus.github.io/DotNetProve/topics/exceptions.html#checking-generated-zero-handlers), enable `ZeroExceptionHandling` and check the rewritten assembly under `obj/Release/zero03/<target>/reflection/` with its target core library and `BflatLib.dll`. Check writes before a throw, typed catches and the effect of any generated finally. Ordinary exception clauses on ZeroCore, aliased frame fields and unsupported callbacks stay unresolved.

For [Zero cleanup](https://onurgumus.github.io/DotNetProve/topics/exceptions.html#what-a-conditional-cleanup-proof-covers), report the `nativeRuntime` assumptions on both proofs and counterexamples for temporary rounds, scratch, locks and fibers. Treat an unrecognized cleanup, lock log or pool implementation as unresolved. Check the matching SDK build. Leave skipped cross-frame resource accesses and nested scratch address probes unresolved. Use `--require-unconditional` when those assumptions are unacceptable. Test cleanup natively. For a fresh `ConcurrentDictionary<int, int>`, check a stored zero and a missing key, then check `Count` after recovery. A single drained fiber cannot establish safety under other schedules.

For `Arena.Scratch` or `ScratchOnStack`, check the value written through the integral `ref` argument and the exception path separately. Use one known positive byte allocation. Keep nested address probes and oversized allocations unresolved. Check retained capacity at an idle checkpoint after an unguarded temporary round. Include a path that skips the round. A direct null test on a caught exception's `Message` requires the live exception assumption.

For a throw from `Temporary.Run<T>` with a scalar result, default checks assume successful exception promotion. Use `--zero-promotion-oom --widths 32,64` to check both the original exception and a replacement `OutOfMemoryException` if copying into the parent fails. Check pre-throw writes in both handlers. If the replacement can escape, verify the enclosing handler or the method's `Throws` contract. Inspect the Zero exception promotion contract. This assumes a live reserved exception. Leave reserve exhaustion and unrelated allocation failures open.

For [Zero Catch.Run](https://onurgumus.github.io/DotNetProve/topics/exceptions.html#recovering-with-zero-catch.run), check each target with its own core library and SDK references. Test the error and the result together. On failure, `out` gets the default value and `ref` keeps earlier writes. On WebAssembly, check the selected core for recovery support and the host for `try_table`. SDK 0.25.0 and earlier terminate on a throw. Leave unsupported callbacks and uncertain processor fault recovery open.

For [Zero Catch.RunAsync](https://onurgumus.github.io/DotNetProve/topics/exceptions.html#awaiting-zero-catch.runasync), await the call directly in a static `Task<bool>` spec. Check a factory throw and a fault after `Task.Yield()` separately. WebAssembly can consume a completed task but cannot suspend. Use a synchronous wrapper to check a rethrow with exception attributes. A sequential proof leaves scheduling open.

For [cancellation](https://onurgumus.github.io/DotNetProve/topics/exceptions.html#checking-cancellation), use a Boolean input to check both fixed token states. Leave a forwarded
`CancellationToken` parameter unconstrained. Reading its live state remains
unresolved. Zero can inspect a returned `Task.FromCanceled` on WebAssembly. Awaiting it inside the callback throws `TaskCanceledException`, and a requested token's `ThrowIfCancellationRequested()` throws `OperationCanceledException`. Both require recovery support on WebAssembly. Use the exact escaping type for `Throws` and `MustThrow`. Leave live sources, timers and registrations open.

## Discover and verify exception contracts

To infer [Throws or NoThrow](https://onurgumus.github.io/DotNetProve/topics/discover-contracts.html#discovering-contracts), use `--suggest` with the relevant widths. Review the full list as one declaration. It covers the existing domain, including failures of recognized argument guards when inferring exception types. A list cannot establish `MustThrow`. Rebuild and rerun discovery after accepting a precondition. Discovery withholds suggestions that depend on a separate contract proof.

For [exception contracts over MCP](https://onurgumus.github.io/DotNetProve/reference/mcp.html#check-exception-contracts),
check that the server advertises `NoThrow`, `Throws` and `MustThrow`.
Read `discover_rules` suggestions in `discovery.methods[].suggestions`.
Keep the complete `Throws` list. Verify rejection with a separate
`MustThrow` spec on the invalid inputs using `prove_temporary` or
`prove_project`. Confirm that each named check appears at every requested
width. Older servers can silently omit these checks.
