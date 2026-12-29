# Check arena lifetimes

An **arena** is a block of memory that hands out space to many objects and frees
all of them at once. A server can put everything it creates for one database row in
an arena, free it, and reuse the same memory for the next row. The danger is a
reference that outlives the row. It still points at the memory, and the memory now
holds something else.

DotNetProve can check that no such reference is left behind. You mark a method with
`[NoEscape]`, and the checker follows references to objects created inside the
arena scope.

These checks are for ZeroCSharp, an SDK for building C# and F# programs without the
.NET runtime. Such programs have no garbage collector, so they use arenas to free
memory.

**Who can skip this page:** if you don't use ZeroCSharp, your objects belong to the
.NET garbage collector, which keeps an object alive as long as something can reach
it. For rules about who may use a buffer, read
[Check ownership transfers](ownership-transfers.md) instead. You can still run the
[explicit arena example](#explicit-arena-example) without installing ZeroCSharp.

## Words used on this page

| Word | Meaning |
| --- | --- |
| Object scope | A `using` block. Objects created inside it live in the arena and are freed when the block ends. |
| Disposal | The end of the scope, when `Dispose` runs and the memory is reclaimed. |
| Row, row reference | An object created inside a scope, or a reference to one. The examples read one database row per scope. |
| Escape | What a reference does when it gets out of its scope, for example through a return value or a field. |
| Dangling reference | A reference to memory that has already been reclaimed. |
| Allocator | Whatever currently supplies memory for `new`. Opening a scope makes the arena the active allocator. |

## Choose a scope

| Your program | Where to start |
| --- | --- |
| A synchronous loop in a Zero SDK project | A [temporary scope](#temporary-scopes-in-zerocsharp) |
| The caller owns the storage, or you need to choose what to copy out | An [explicit arena](#explicit-arena-example) |
| A one-shot program that runs and exits | Keep its ordinary entry point |

There are two separate checkers:

- **The native SDK** checks supported temporary scopes at build time, without
  attributes.
- **DotNetProve** checks a method that opens a scope when you mark it with
  `[NoEscape]` in C# or `[<NoEscape>]` in F#. Add `CheckOwnership` to
  [check transfers](ownership-transfers.md) too. Temporary scopes need
  DotNetProve 0.1.11 or newer.

A pass in one checker does not establish a pass in the other.

## Explicit arena example

In ZeroCSharp, disposing `arena.OpenObjectScope()` reclaims the objects created
inside the block. An ordinary string reference can still point at that storage.

The examples below use the experimental `NoEscape` attribute. If your project doesn't
have the Zero attributes, take them from [Prove.cs](../../annotations/Prove.cs) or
[Prove.fs](../../annotations/Prove.fs).

This method reads names from a database, prints each one and adds up their lengths:

```csharp
[NoEscape]
static int Count(Arena arena, DbDataReader reader)
{
    int total = 0;
    while (reader.Read())
    {
        unsafe
        {
            using (arena.OpenObjectScope())
            {
                string name = reader.GetString(0);
                Console.WriteLine(name);
                total += name.Length;
            }
        }
    }
    return total;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the Zero SDK types described in this section"
open System.Data.Common

[<NoEscape>]
let count (arena: Arena) (reader: DbDataReader) =
    let mutable total = 0
    while reader.Read() do
        use scope = arena.OpenObjectScope()
        let name = reader.GetString(0)
        System.Console.WriteLine(name)
        total <- total + name.Length
    total
```

The caller owns the arena and the reader. Each pass through the loop opens a scope,
creates `name` in the arena and frees it at the end of the block. If the first name
is "Ada", `total` becomes 3. That integer is a copied value, so it can cross the
scope boundary, and the method proves.

These changes can leave a dangling reference:

- returning `name`
- saving it to a field or an array
- using it in the next iteration

For F#, see the tests that open the scope with a
[`use` binding](../../tests/no-escape-fsharp/Rows.fs).

The method can allocate within the supported model. A separate `[NoAlloc]` check
forbids allocations.

### Keep a string after the scope

Copy it through the active scope while the row is live:

```csharp
[NoEscape]
static string KeepCopy(Arena arena, DbDataReader reader)
{
    unsafe
    {
        using var scope = arena.OpenObjectScope();
        return scope.CopyOut(reader.GetString(0));
    }
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the Zero SDK types described in this section"
[<NoEscape>]
let keepCopy (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    scope.CopyOut(reader.GetString(0))
```

The copy belongs to the previous allocator, the one that was active before this scope
opened, and follows **its** lifetime. That allocator must outlive the row and allocate
outside the storage being rewound, meaning the arena memory about to be reused.

### Run it

Try the [C# tests](../../tests/no-escape/Rows.cs) from a clone of the repository, with
the prover [run from the same clone](../cli.md#run-from-source). The file declares the
arena signatures itself, so it needs no database or ZeroCSharp installation. `ReturnRow` contains the mistake:

```csharp
[NoEscape]
static string ReturnRow(Arena arena, DbDataReader reader)
{
    using (arena.OpenObjectScope()) return reader.GetString(0);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the Zero SDK types described in this section"
[<NoEscape>]
let returnRow (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    reader.GetString(0)
```

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only Count
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only ReturnRow
```

`--only` picks one method by name. Look for these lines. Times will vary.

```text
ok   Count (nint 64): proved [98 ms]
FAIL ReturnRow (nint 64): [NoEscape] possible arena escape through the return value at Rows::ReturnRow IL_001a [36 ms]
```

`ReturnRow` fails because it returns a string allocated inside the arena scope. By the
time the caller reads the string, its memory has been reclaimed.

## Following helper calls

Mark the entry point once. The checker follows helper bodies automatically,
including helpers in other assemblies. A helper can give its caller the row
string while the row is still live.

```csharp
static string Name(DbDataReader reader) => reader.GetString(0);
static int Measure(string text) => text.Length;

[NoEscape]
static int MeasureRow(Arena arena, DbDataReader reader)
{
    unsafe
    {
        using (arena.OpenObjectScope())
            return Measure(Name(reader));
    }
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the Zero SDK types described in this section"
let name (reader: DbDataReader) = reader.GetString(0)
let measure (text: string) = text.Length

[<NoEscape>]
let measureRow (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    measure (name reader)
```

Here `Name` allocates in the caller's active scope. `Measure` reads the
string and returns a number.

### A helper that stores the string

A helper that saves the string in a static field fails at the store. The message names
the helper and its callers. In the tests, `ForwardedStore` calls `Forward`, which calls
`Remember`, which writes the field:

```text
FAIL ForwardedStore (nint 64): [NoEscape] possible arena escape through a static field at RowHelpers::Remember IL_0001 called from RowHelpers::Forward called from RowHelpers::ForwardedStore
```

With `--report msbuild` and the helper's PDB (the debug symbols file next to its DLL),
the report also points to the write in the helper's source file.

### Helpers and scopes

The checker tracks the receiver (the object a method is called on), each argument and
the active allocator separately. That has these effects:

- A helper called inside a row scope can publish a new row object even if it takes
  no arguments, because its `new` uses the active arena. Publishing means storing the
  object where other code can reach it.
- A helper called outside the scope can open its own scope. It must copy out any
  string it creates there before returning it.
- Opening another scope while one is active is unsupported.

### Recursive helpers

For recursive calls, the checker revisits callers as more return lifetimes become
known. A result covers normal returns only. It does not establish termination, so
recursion that never ends for some inputs can still pass.

A helper with no known normal return, or with more than 256 lifetime combinations,
leaves the method unverified.

### Finding the helper's code

Use the implementation assembly for each dependency, the DLL that contains method
bodies. The CLI searches neighboring assemblies by default. Pass
`--ref path/to/Library.dll` if needed. See the
[F# examples calling C# helpers](../../tests/no-escape-fsharp/Rows.fs).

## Other `using` blocks in the method

A method often has more to close than its scope. Suppose this one also needs a counter
that gives something back when the row is done:

```csharp
[NoEscape]
static int CountInRow(Arena arena, DbDataReader reader)
{
    using var scope = arena.OpenObjectScope();
    using var counter = new Counter();
    return counter.Add(reader.GetString(0));
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the Zero SDK types described in this section"
[<NoEscape>]
let countInRow (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    use counter = new Usings.Counter()
    counter.Add(reader.GetString(0))
```

`Dispose` runs on every way out of a `using` block: at its end, on an early `return` and
after an exception. So the checker follows it on each of them, like any other helper. In
this method the counter's `Dispose` runs first, while the row is still there. `Dispose` of
`Counter` only sets a number, so the method proves.

These fail:

- a `Dispose` that stores the object, for example to use it again later. The object is
  part of the row, and gone when the scope ends.
- a `using` around an object from a scope that has already ended

The checker has to know which `Dispose` runs. It does when the `using` statement creates the
object with `new`, or when the variable's own type is a sealed class of the same assembly.
Otherwise the method is skipped. So is a `finally` block you wrote yourself, unless it does exactly what a
`using` does. F# `use` works the same way.

See the [C# tests](../../tests/no-escape/Usings.cs) for more methods that prove and fail.

## What a lifetime result covers

| Result | Meaning |
| --- | --- |
| **Proved** | No modeled row reference escapes or is read after disposal on any analyzed path. |
| **Possible arena escape** | The check fails. A row reference may get out of its scope. |
| **Possible use after object scope disposal** | The check fails. A row reference may be read after its scope ended. |
| **Skipped** | The check also fails. The checker met something it doesn't support, so the question is open. |

A proof covers normal execution. It says nothing about exceptions escaping a scope,
native memory usage or arithmetic overflow.

### Why a correct method can fail

The two "possible" results are cautious:

- The checker considers both sides of branches, even when a path is infeasible, meaning
  that no input can take it.
- It rejects all field and array stores of row references, including stores into
  another row object.
- There is no solver witness, so the message shows no example input.

### What is skipped

- missing helper bodies
- calls with unresolved virtual dispatch, where the checker can't tell which override
  runs
- generic and by-reference helpers
- constructors of generic classes, structs and classes with ownership attributes
- manual disposal and nested scopes
- `catch`, and a `finally` that isn't from a [`using`](#other-using-blocks-in-the-method)
  or `foreach`
- arbitrary closures
- async state machines outside the [Zero request subset](#directly-awaited-zero-request-helpers)

These are examples, so check for `skipped` in your own results.

Combining attributes still requires each check to pass. The ordinary contract checker
can skip a method containing `try/finally`, which is what a `using` block compiles to.

### How the check works

You can skip this part. The checker follows compiled IL, the instructions in your DLL,
through branches and loops until the set of possible lifetimes stops changing. It tracks
arguments, locals and the evaluation stack, where IL keeps intermediate values.

Each disposal expires the current row's references, even when the next iteration opens a
scope at the same instruction. The checker looks in the compiler's `finally` for a
matching disposal. It supports consecutive scopes.

On the way out of nested `using` blocks, it applies their disposals from the inside out,
each with the allocator that is active at that moment.

### What the check trusts

The model assumes valid IL and the ZeroCSharp implementations of these APIs:

- `OpenObjectScope`, `Dispose` and `CopyOut(string)`
- reader `Read()` outside the scope, `GetString(int)`, and disposing the reader
- string length and two-string concatenation
- synchronous `Console.WriteLine(string)`

The reader must come from ADO.NET, Microsoft.Data.Sqlite, Npgsql or ZeroCSharp's data
libraries. A method that makes a reader of your own class, or takes one as a
parameter of that class, is skipped. So is a method that reads rows and takes
a value whose class, or a base class of it, the checker can't find. Pass the
missing assembly with `--ref`. A parameter of type `DbDataReader` itself is
trusted, whatever class the caller passes.

It assumes these specific APIs, including reader overrides, do not retain row references
or publish internal allocations. It does not inspect their implementations, type
initializers or native code. Do not apply the result to a custom reader or a redirected
console that can retain the string.

The checker also tracks arrays, boxing, `new object()` and `new string(char, int)`.

Keep the `unsafe` block and review the runtime assumptions.

## Temporary scopes in ZeroCSharp

This section needs a Zero SDK that provides `Temporary.Open()`. You can use the same
check on C# `using` and F# `use` bindings. These methods are from the
[C# tests](../../tests/zero/Temporary.cs):

```csharp
[NoEscape]
static int TemporaryReadCell()
{
    using var round = Temporary.Open();
    int[] cells = new int[1];
    cells[0] = 20;
    return cells[0];
}

[NoEscape]
static int TemporaryLate()
{
    byte[] data;
    using (Temporary.Open()) data = new byte[4];
    return data.Length;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the Zero SDK types described in this section"
[<NoEscape>]
let temporaryReadCell () =
    use round = Temporary.Open()
    let cells = Array.zeroCreate<int> 1
    cells[0] <- 20
    cells[0]

[<NoEscape>]
let temporaryLate () =
    let data =
        use round = Temporary.Open()
        Array.zeroCreate<byte> 4
    data.Length
```

`TemporaryReadCell` proves. It reads the number 20 while the scope is open and returns
the number. `TemporaryLate` fails with `possible use after object scope disposal`,
because `data.Length` is read after the scope closed. Such a read fails even if the next
scope reuses the storage.

The cleanup that the compiler generates must dispose the token it opened, the value
returned by `Temporary.Open()`.

A `NoEscape` check can follow reads and writes of primitive array elements
inside a temporary scope. Check array bounds separately.

### Which assemblies to pass

| You check | Pass |
| --- | --- |
| Any temporary scope | The matching zerocore, which is ZeroCSharp's core library, with `--corelib`. The implementation of `BflatLib.dll`, the library that contains the arena types, with `--ref`. |
| F# `temporary { }` | Also the Zero implementations of `FSharp.Control.dll` and `FSharp.Core.dll`. |

Run with `--widths 32,64`, which repeats the check for 32-bit and 64-bit processes, and
inspect each named verdict. Try a valid read before disposal and repeat it after
disposal. For F#, check both optimization modes.

### F# `temporary { }`

F# can also open the scope with a builder, a block that wraps your code. This is from
the [F# tests](../../tests/zero-temporary/Rounds.fs):

```csharp
static int[]? saved;

[NoEscape]
static int Size(int n)
{
    using var round = Temporary.Open();
    var cells = new int[n];
    return cells.Length;
}

[NoEscape]
static int Stash(int n)
{
    using var round = Temporary.Open();
    var cells = new int[n];
    saved = cells;
    return cells.Length;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/zero-temporary/Rounds.fs"
[<NoEscape>]
let size n =
    temporary {
        let cells: int[] = Array.zeroCreate n
        return cells.Length
    }

[<NoEscape>]
let stash n =
    temporary {
        let cells: int[] = Array.zeroCreate n
        saved <- cells
        return cells.Length
    }
```

`size` proves. `stash` fails because it stores the array in `saved`, a static, before
the scope ends.

**What the model trusts:**

- The builder copies a returned string out, and accepts unit and supported primitive
  results.
- A string created by `String(s.AsSpan())` inside the scope still belongs to that scope.
  Storing it in a static before returning it fails.
- Zero's `Array.zeroCreate` allocates in the current scope.
- The runtime implements allocation, copying and cleanup correctly. These checks cover
  normal execution.

**What it does with the compiled builder.** You need this only when a check is skipped.
The F# compiler turns the block into calls on the builder.

- The checker checks each inlined `Return` or `Zero` against the matching `Finish` on the
  active scope. Conditional returns can share a `Finish` through forward jumps.
- When the compiler keeps `Delay` and `Run`, the checker follows the generated callback
  under the temporary allocator. It applies the enclosing function's `CheckOwnership` to
  fresh allocations in that callback.
- It supports a fresh closure capturing only the builder, supported scalar values (single
  values such as numbers) and strings. Other callback shapes can be skipped.

### Where the SDK and DotNetProve differ

- A proof of the callback checks reference lifetimes only. The native SDK rejects a
  retained builder callback with `ZERO036`, because it can allocate a closure before the
  scope opens.
- With optimization off, use `use scope = Temporary.Open()` and finish reading the result
  before disposal.
- The SDK can also refuse conditional returns that DotNetProve can follow.
- The C# `Temporary.Run` callback overloads are outside this proof model.

## Directly awaited Zero request helpers

An async request handler starts tasks, and the request's memory is freed when the request
ends. This check looks for tasks and references that are left behind.

For a native `Temporary.AsyncHandler`, mark the static handler or one of its
helpers with `[NoEscape]` or `[<NoEscape>]`. These methods are from the
[C# tests](../../tests/zero-temporary/Requests.cs):

```csharp
[NoEscape]
static async Task<int> Count(int id)
{
    int first = await Read(id);
    return await Read(first);
}

[NoEscape]
static async Task<int> Drop(int id)
{
    int first = await Read(id);
    _ = Read(first);
    return first;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses the Zero SDK types described in this section"
[<NoEscape>]
let count (id: int) = task {
    let! first = read id
    let! next = read first
    return next
}

[<NoEscape>]
let drop (id: int) = task {
    let! first = read id
    read first |> ignore
    return first
}
```

`Count` proves, because it awaits each task where it starts it. `Drop` starts a second read and
never waits for it, so it fails with `possible unjoined request task`.

With a Zero SDK that provides `Temporary.Delay(int)`, use
`await Temporary.Delay(10);` in C# or `do! Temporary.Delay(10)` in F#.
The value stores a duration. The timer starts only when the handler suspends,
and the request stays alive through the wait. The checker still reports a
static store of a temporary list after the wait, as in `Leak` and `leak`.
This proof covers object lifetime. It gives no guarantee about timer accuracy
or eventual completion.

### What you need

- DotNetProve 0.1.12 or newer for task helpers. For `Temporary.Delay(int)`,
  use a [source build](../cli.md#run-from-source) with delay support.
- The checked SDK's implementation assemblies, passed as [above](#which-assemblies-to-pass),
  including a `BflatLib.dll` with request tracking.
- A method that returns `Task<int>` and takes either no arguments or one integer.
- A caller that keeps the returned task in the same request and waits for it.

### What is checked

The checker inspects every instruction in the C# state machine or
[F# task continuations](../../tests/zero-temporary/Requests.fs), the code the compiler
generates to resume after an `await`. It follows same-assembly helpers and checks each use
for a direct `await` or `let!`.

These fail:

- a static store
- dropping a task
- saving a task for a later wait

These remain unsupported:

- `Task.Delay` and manual continuation registration with `OnCompleted` or `UnsafeOnCompleted`
- unknown calls
- recursion
- other parameter types
- combining this check with ownership annotations

### What it assumes

This is a normal-path lifetime check under the SDK's request discipline. It assumes:

- compiler-generated task machinery
- the SDK's checks on the caller
- a runtime that keeps the allocator alive and drains started tasks before cleanup, meaning
  that it waits for them to finish

It does not verify external callers, type initializers, exception propagation, termination
or the implementation of the scheduler. Run the native tests for faults, cancellation and
failed wait registration.

## Zero collections

For [Zero collection checks](../../tests/zero/Loans.cs), supply the selected
zerocore with `--corelib` and the implementation of `BflatLib.dll` with `--ref`.

- The checker recognizes `CollectionsMarshal.AsSpan` in zerocore, and array `AsSpan`
  overloads in BflatLib that forward to a zerocore span constructor.
- It assumes Zero lists, queues and stacks with a saved `CollectionHome` allocate
  replacement storage in their original home, the allocator the collection started with.
  This lets an outer list grow inside a scope. Its elements still have to survive the
  scope.
- It does not verify the allocator itself.
