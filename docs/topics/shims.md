# Model a library with a proof shim

Your code calls a library, and the prover skips the check because it can't
follow what the library does. If you can describe the part you use, you can
still check your own code around it.

A **shim** is a separate .NET assembly containing your model of that library: a
small stand-in with the same types and methods. With `--shim`, the prover reads
your original compiled application and uses the model wherever the code calls
the library. It leaves the application's files untouched.

The result is only as good as the model, so every full proof is reported as
`conditional`. This page shows [one worked example](#check-a-permission-before-a-save),
then the [rules for writing a model](#writing-a-model).

The commands run the C# projects in the repository. The F# tabs show the
corresponding application, model and proof code. Open
`Microsoft.EntityFrameworkCore` in the application and proof files.

## Check a permission before a save

Can an unauthorized caller cause a database save? The
[EF Core experiment](../../experiments/shims/README.md) asks that about two
methods in [Orders.cs](../../experiments/shims/App/Orders.cs). EF Core is a
database library for .NET, and `SaveChanges` is the call that writes.

```csharp
    public static bool TrySave(DbContext db, bool authorized)
    {
        if (!authorized) return false;
        return db.SaveChanges() > 0;
    }

    // Same return value, but checks permission after requesting the write.
    public static bool TrySaveTooEarly(DbContext db, bool authorized)
    {
        int saved = db.SaveChanges();
        return authorized && saved > 0;
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses Microsoft.EntityFrameworkCore.DbContext in the application project"
module Orders =
    let trySave (db: DbContext) authorized =
        authorized && db.SaveChanges() > 0

    let trySaveTooEarly (db: DbContext) authorized =
        let saved = db.SaveChanges()
        authorized && saved > 0
```

Without a shim, the prover skips these checks, because it can't follow the real
`DbContext`. The [model](../../experiments/shims/Model/DbContext.cs) replaces it
with a class that has the same name and the one method needed:

```csharp
namespace Microsoft.EntityFrameworkCore;

public class DbContext
{
    protected DbContext() { }

    public virtual int SaveChanges() => throw new System.NotSupportedException();
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Separate shim assembly with the namespace of the real package"
namespace Microsoft.EntityFrameworkCore

type DbContext() =
    abstract member SaveChanges: unit -> int
    default _.SaveChanges() = raise (System.NotSupportedException())
```

The [specs](../../experiments/shims/Specs/Checks.cs) override that method with
one that counts calls and returns a number the spec chooses:

```csharp
sealed class SaveProbe : DbContext
{
    public int NextResult;
    public int SaveCalls;

    public override int SaveChanges()
    {
        SaveCalls++;
        return NextResult;
    }
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses Microsoft.EntityFrameworkCore.DbContext in the proof project"
[<Sealed>]
type SaveProbe() =
    inherit DbContext()
    member val NextResult = 0 with get, set
    member val SaveCalls = 0 with get, set

    override this.SaveChanges() =
        this.SaveCalls <- this.SaveCalls + 1
        this.NextResult
```

`SavePolicy` then says that an authorized caller triggers exactly one save and
an unauthorized caller triggers none:

```csharp
    [Prove]
    static bool SavePolicy(bool authorized, int entries)
    {
        var db = new SaveProbe { NextResult = entries };
        bool saved = Orders.TrySave(db, authorized);
        return saved == (authorized && entries > 0)
            && db.SaveCalls == (authorized ? 1 : 0);
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses SaveProbe and Orders above"
[<Prove>]
let savePolicy authorized entries =
    let db = SaveProbe(NextResult = entries)
    let saved = Orders.trySave db authorized
    saved = (authorized && entries > 0) &&
        db.SaveCalls = (if authorized then 1 else 0)
```

### Run it

Build the application and specs against the real package and build the model
separately. With Z3 on PATH or `Z3` set, run these commands from the repository root.

```sh
dotnet build experiments/shims/Specs -c Release
dotnet build experiments/shims/Model -c Release
dotnet run -c Release --project src/DotNetProve -- \
  experiments/shims/Specs/bin/Release/net10.0/Specs.dll \
  --shim Microsoft.EntityFrameworkCore=experiments/shims/Model/bin/Release/net10.0/Model.dll \
  --only SavePolicy --report json
```

The value after `--shim` has two parts: the name of the library's assembly, then
the path to your model.

The result is `conditional`. The claim holds if the model is right.

Now change the filter to `LateAuthorization`, which checks `TrySaveTooEarly` with
the same rule. It is `refuted` when `authorized = false`. The method returns
`false`, as it should, but only after it has requested a save.

### What this does and doesn't show

Both results depend on an override that records calls and returns a symbolic
integer, one that stands for every possible `int`. They leave real database
effects and exceptions unverified.

## Writing a model

### Set up the assemblies

- Write the option as `--shim Name=model.dll`. `Name` is the dependency's
  case-sensitive assembly name. `model.dll` is a compiled implementation DLL.
- Keep the model outside the application output.
- Supply the original DLL beside the specs or with `--ref`, including when using
  `--no-neighbours`.
- The original assembly identity must match the references, including version
  and public key token. The model may have its own name and version.

### Match the library's shape

- Model every referenced type and directly referenced method of the library in
  the assemblies you supply, even with `--only`. A shim replaces an entire dependency.
  There is no fallback to individual methods of the real DLL.
- Use matching namespaces, type names, base types, signatures and dispatch.
  Dispatch means whether a method is static, virtual and so on.
- Give methods ordinary bodies in the [supported subset](../support.md).
- Use non-generic classes.

### Make the model honest

- Model all outcomes relevant to the claim, for example with symbolic parameters
  as `NextResult` does above. A model that always succeeds can't show you what
  happens on failure.
- Check a deliberately faulty version of your code to make sure the model
  exposes it. `LateAuthorization` does this job in the example.
- The specs can inspect model fields such as call counters. Keep those fields
  out of the application.

## Limits

- The specs, CoreLib, framework facades (assemblies that only point to types
  elsewhere), `System.*` assemblies and FSharp.Core cannot be replaced.
- Shims cannot be combined with replay, inference or discovery. The CLI does not
  run models to reproduce counterexamples.
- Invalid bindings exit with code 2.

## Reading results from a shim run

Every check in a shim run carries the same assumptions, including callers and
checks that may not use a model. You can see the assumptions here:

| Output | Where the assumptions appear |
| --- | --- |
| Text | Listed in the output. |
| JSON | In the top-level [`shims` array](../reference/reports.md#json-reports). |
| MSBuild | In the warning `PROVE010`. |

Run without shims to check the original dependencies.
