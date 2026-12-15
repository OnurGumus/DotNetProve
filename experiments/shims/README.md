# Proof-only database shims

Both examples use [`--shim`](../../docs/cli.md#proof-shims) to check the
original application IL with a proof-only database model. Each runner
builds the prover from this checkout and inspects individual JSON results.
Every model result depends on the assumptions below.

## Can an unauthorized request call SaveChanges?

[Orders.cs](App/Orders.cs) has two implementations. Both return false when the
caller lacks permission. One calls `SaveChanges()` before checking permission.
The experiment checks both versions with a small substitute for EF Core's
`DbContext`.

From the repository root, with Python 3, the .NET 10 SDK or newer and Z3
available in `z3/<rid>`, on PATH or via `Z3`, run

```sh
python3 experiments/shims/run.py
```

The runner builds this checkout's prover, the example and the model. It
checks each result at both 32 and 64 bits. With EF Core 10.0.12 the prover
skips all three checks on the internal `DbContext._sets` field. With the
model, the results are

| Spec | What it checks | Result under the model |
| --- | --- | --- |
| SavePolicy | Guarded implementation, return value and save count | Conditional |
| ResultOnly | Late permission check, return value alone | Conditional |
| LateAuthorization | Late permission check, return value and save count | Refuted when `authorized = false` |

The last step runs the faulty example with the real EF Core base class and
the same override. For `authorized = false` and a simulated result of one
entry it returns false and calls the override once. No database is involved.

## What the shim does

The application and [specs](Specs/Checks.cs) compile against EF Core.
Build the [model](Model/DbContext.cs) separately. After running the example,
check the guarded implementation with the same application and specs DLLs.

```sh
dotnet src/DotNetProve/bin/Release/net10.0/DotNetProve.dll \
  experiments/shims/Specs/bin/Release/net10.0/Specs.dll \
  --shim Microsoft.EntityFrameworkCore=experiments/shims/Model/bin/Release/net10.0/Model.dll \
  --only SavePolicy --widths 32,64
```

The model supplies an empty base constructor and a virtual method slot.
The sealed `SaveProbe` override records calls and returns the spec's arbitrary
32-bit integer. Both permission values and every integer are checked. The
guarded method must request exactly one save for an authorized caller and
zero otherwise. Success requires permission and a positive result.

This checks calls to the override under normal return. It leaves EF change
tracking, exceptions, transactions and durable writes unverified. Keep the
model out of runtime builds.

## ZeroCSharp

The [zero03 experiment](zero/App.cs) asks whether an order update requests a
commit exactly when one row changed. It uses the SDK's ZeroCore throughout
and substitutes a [model of the Data library](zero/Model.cs) that implements
three operations.

From the repository root with the ZeroCSharp.Sdk and ZeroCSharp.Data packages
in your NuGet cache, run

```sh
python3 experiments/shims/zero/run.py 0.24.0-test.w970803527
```

Set `Z3` to the solver path if it is absent from PATH. The argument
is the matching zero03 SDK and Data version installed locally. The version
shown is the test build used here.

The [runner](zero/run.py) compiles the application against the real
`ZeroCSharp.Data.dll` and the SDK's `System.Private.CoreLib.dll` using
Roslyn with `-nostdlib`. It then compiles a separate model in a temporary
directory. Only the [proof harness](zero/Specs.cs) compiles against the
model, which exposes the row count and call counters. DotNetProve reads
the original application IL with `--corelib` pointing at ZeroCore and
`--ref` pointing at the application and real data library. The flag
`--shim ZeroCSharp.Data=<model-path>` selects the model. The model stays out of
the NuGet cache and native builds.

For non-null command and transaction inputs, the spec resets the counters
and supplies any signed 32-bit row count. It checks one update call and the
counts of commit and rollback requests. The correct version requests exactly
one commit for one row and exactly one rollback otherwise. The faulty
`>= 0` version also commits when no order matched or several rows changed.
The first passed conditionally and the second was refuted at native integer widths
16, 32 and 64. The separate zero-row check reproduced the fault at each width.

The model assumes calls return normally. It counts requests and leaves their
order, transaction enlistment, actual SQL effects and native code unverified.
The widths are solver settings for the same IL. No target device was run.
