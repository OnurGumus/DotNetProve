# Trust a contract for outside code

DotNetProve reads compiled .NET code. It can't read a remote service, native
code or some framework methods, so a spec that reaches one is skipped.

A **trusted contract** says what such a method needs and what it returns.
DotNetProve then uses the contract at each call and never looks at the method.
To replace a whole library instead of one method, write a
[proof shim](shims.md).

## An example

```csharp
static class ExternalScoring
{
    // Too complex to prove. Imagine a remote call.
    public static int Calculate(int customer) => (int)(Math.Sin(customer) * 100);
}

static class TrustedContracts
{
    [AssumeContract("ExternalScoring::Calculate")]
    static int Scoring(int customer)
    {
        Contract.Requires(customer > 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        Contract.Ensures(Contract.Result<int>() <= 100);
        return 0;
    }
}

static class Checks
{
    [Prove]
    static bool InRange(int customer)
    {
        Prove.Assume(customer > 0);
        return ExternalScoring.Calculate(customer) <= 100;
    }

    [Prove]
    static bool AnyCustomer(int customer) => ExternalScoring.Calculate(customer) <= 100;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

module ExternalScoring =
    [<NoCompilerInlining>]
    let calculate (customer: int) = int (System.Math.Sin(float customer) * 100.0)

module TrustedContracts =
    [<AssumeContract("ExternalScoring::calculate")>]
    let scoring (customer: int) =
        Contract.Requires(customer > 0)
        Contract.Ensures(Contract.Result<int>() >= 0)
        Contract.Ensures(Contract.Result<int>() <= 100)
        0

module Checks =
    [<Prove>]
    let inRange (customer: int) =
        Prove.Assume(customer > 0)
        ExternalScoring.calculate customer <= 100

    [<Prove>]
    let anyCustomer customer = ExternalScoring.calculate customer <= 100
```

The attribute names the real method. `Scoring` has the same parameters and
result, and its `Requires` and `Ensures` are the contract. The specs call the
real method as usual.

```text
ok   Scoring (nint 64): proved (the contract is possible, ExternalScoring::Calculate(Int32)Int32 is not checked)
ok   InRange (nint 64): proved (conditional on the trusted contract TrustedContracts::Scoring for ExternalScoring::Calculate(Int32)Int32)
FAIL AnyCustomer (nint 64): breaks the Requires of TrustedContracts::Scoring at Checks::AnyCustomer IL_0001 when customer = 0 (0x0) (conditional on the trusted contract TrustedContracts::Scoring for ExternalScoring::Calculate(Int32)Int32)
```

- `InRange` is [**conditional**](assumptions.md). It holds if the real method keeps the contract.
- `AnyCustomer` fails, since the contract needs a positive customer.
- `Scoring` itself is proved, which only shows that the contract is possible.

Here the contract is wrong: the real method returns a negative number for some
customers. DotNetProve can't tell you that. Test the real method against the
contract, or check its result at run time.

Here is the trusted declaration on its own. For F#, place the modules
above in `namespace global` so the compiled target name is
`ExternalScoring::calculate`.

```csharp
[AssumeContract("ExternalScoring::Calculate")]
static int Scoring(int customer)
{
    Contract.Requires(customer > 0);
    Contract.Ensures(Contract.Result<int>() >= 0);
    Contract.Ensures(Contract.Result<int>() <= 100);
    return 0;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

[<AssumeContract("ExternalScoring::calculate")>]
let scoring (customer: int) : int =
    Contract.Requires((customer > 0))
    Contract.Ensures((Contract.Result<int>() >= 0))
    Contract.Ensures((Contract.Result<int>() <= 100))
    0
```

## Why the contract has a body

A contract such as "greater than 5 and less than 3" can't be met by any
result. Trusting it would let you prove anything. The body prevents that by
giving one result that meets the `Ensures` for every input the `Requires`
allows. If the body doesn't, the contract fails, and so does every spec that
uses it.

Callers never see the value the body returns. They know only the `Ensures`.

## Model a database or HTTP call inside a function

An invoice reads a price from a database and adds one. The price can be
any integer from 0 to 100. Can a receipt rely on the invoice being positive?

Give the database adapter a model with `ContractModel`. In the function
that needs it, put `Prove.UseContract` immediately after the last contract
clause. Ordinary `Requires` and `Ensures` trigger verification. Neither
function needs a separate Boolean spec or a `Prove` attribute.

In [C#](../../tests/trusted-contracts/Specs.cs), add
`using System.Diagnostics.Contracts;` at the top of the file and put the
methods in a `Prices` class. In [F#](../../tests/trusted-contracts-fsharp/Specs.fs),
put the example in the `Prices` submodule of `Orders`. Replace the throwing
`Read` stub with your database adapter. The invoice calls that adapter
at runtime. Only the prover uses the stored price model.

```csharp
static int Read(int id) => throw new System.NotImplementedException();

[ContractModel("Prices::Read")]
static int StoredPrice(int id)
{
    Contract.Requires(id > 0);
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 100);
    return 0;
}

static int Invoice(int id)
{
    Contract.Requires(id > 0);
    Contract.Ensures(Contract.Result<int>() >= 1 && Contract.Result<int>() <= 101);
    Prove.UseContract(nameof(StoredPrice));
    return Read(id) + 1;
}

static int Receipt(int id)
{
    Contract.Requires(id > 0);
    Contract.Ensures(Contract.Result<int>() > 0);
    return Invoice(id);
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let read (id: int) : int = failwith "database"

[<ContractModel("Orders/Prices::read")>]
let storedPrice (id: int) =
    Contract.Requires(id > 0)
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 100)
    0

[<MethodImpl(MethodImplOptions.NoInlining)>]
let invoice (id: int) =
    Contract.Requires(id > 0)
    Contract.Ensures(Contract.Result<int>() >= 1 && Contract.Result<int>() <= 101)
    Prove.UseContract(nameof storedPrice)
    read id + 1

let receipt (id: int) =
    Contract.Requires(id > 0)
    Contract.Ensures(Contract.Result<int>() > 0)
    invoice id
```

The zero in the model shows its clauses are satisfiable. Change the
invoice's promise to exactly one and the proof fails because a positive
price is also allowed. The receipt must establish a positive ID. It can
then use the verified invoice bounds. Both results are **conditional**
on the stored price contract, which appears in both reports. If the model
fails its own proof, neither guarantee is established.

- Use a literal name or `nameof`. A model in another type or module can
  be selected by its compiled name, such as `"Models::storedPrice"`.
  Consecutive hints can select models for different targets.
- The hint applies to the implementation being checked, including supported
  helpers. Keep calls to the modeled dependency out of the public clauses.
  The hint leaves other functions' calls to the same API unchanged.
- Define `CONTRACTS_FULL` only in the proof build and pass that assembly
  to the prover. Run the ordinary build without that symbol. Executing
  `Contract.Requires` directly in an unrewritten proof build can terminate
  the process. The hint never replaces the runtime call. Keep the adapter
  and contracted function visible in F# with `MethodImplOptions.NoInlining`.
- For a task-returning adapter, model its result. The
  [HTTP status example](../../tests/trusted-contracts/Specs.cs) checks
  `ShouldRetry` under an assumed 503 response. Test the real adapter,
  failures and timeouts separately.

## Give one proof its own contract

Suppose a speech service streams audio. You want to check the same receiver
twice, once with a complete response and once with a dropped connection.
Give `AssumeContract` a second argument naming the spec. The selected
contract replaces the default for that target throughout the proof, including
calls through helpers. Other specs keep the default. If there is no default,
other specs use the ordinary implementation or model.

In the [F# streaming example](../../tests/trusted-contracts-fsharp/Specs.fs),
`read index` returns the byte count for one event, zero for completion or
−1 for a disconnect. Both specs call the same `receive` helper. The index
is explicit because a trusted contract has no hidden cursor. Repeated
reads at one index can return different sizes within the allowed range.

| Spec | Witness for `Orders/Speech::read` | What the proof checks |
| --- | --- | --- |
| `complete` | `twoChunks` | Two chunks of 1–4,096 bytes each followed by completion yield a total of 2–8,192 bytes. |
| `interrupted` | `disconnect` | A disconnect after the first chunk yields no completed response. The receiver never asks for a third event. |

Here is the disconnect witness. Its precondition rules out reading index 2
after the disconnect. The caller must establish that precondition on every
read. The [C# version](../../tests/trusted-contracts/Specs.cs) uses a
directly awaited `Task<int>`, so its witness describes the awaited integer.

```csharp
[AssumeContract("Speech::Read", nameof(Interrupted))]
static int Disconnect(int index)
{
    Contract.Requires(index >= 0 && index <= 1);
    Contract.Ensures(index == 0
        ? Contract.Result<int>() >= 1 && Contract.Result<int>() <= 4096
        : Contract.Result<int>() == -1);
    return index == 0 ? 1 : -1;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

[<AssumeContract("Orders/Speech::read", "interrupted")>]
let disconnect (index: int) =
    Contract.Requires(index >= 0 && index <= 1)
    Contract.Ensures(if index = 0 then Contract.Result<int>() >= 1 && Contract.Result<int>() <= 4096
                     else Contract.Result<int>() = -1)
    if index = 0 then 1 else -1
```

In the F# example, try returning `Some first` when the second read reports a disconnect.
`interrupted` then returns false. Both proofs are conditional on the
adapter's behavior. Test the real transport, timing and audio separately.
For streams of arbitrary length, model the events as commands in a
[state machine](../business-rules.md).

A short spec name selects a method in the witness's own type or F# module.
Elsewhere in the same assembly use `Type::Method` with its namespace.
For overloads, use the
full signature from the report, such as `Scenarios::LastDraw(Int32)Boolean`.
The spec needs `Prove`, `ProveFails`, `StateMachine` or `Reachable`.
The prover must find a feasible path to each selected witness. It skips
incompatible spec summaries, calls to scoped targets inside another
witness's clauses and helper callbacks it cannot safely follow.
Check for compiler inlining and confirm each witness name in the
result. Run the whole project to catch misspelled spec names that a filtered
`--only` run can miss. Use matching annotations and prover versions.
Older provers may treat the first argument
as an assembly-wide contract even when a second argument is present.

## Model a sequence of calls

Suppose an audio service returns one chunk, then disconnects. The receiver
passes the same channel ID twice. Which call should see the disconnect?

A `StatefulModel` body describes the transition on **each call**. The
prover runs the body symbolically. In contrast, a regular `AssumeContract`
witness can return any value allowed by its clauses. Give the model a
store named `cursor` and use the channel ID as its key. The first read
sees zero and advances the cursor. The next read sees one.

In [C#](../../tests/trusted-contracts/Specs.cs) use the following class.
In [F#](../../tests/trusted-contracts-fsharp/Specs.fs) put the module inside
`Orders`. Replace the throwing stub with your actual adapter.

```csharp
static class Audio
{
    static System.Threading.Tasks.Task<int> Read(int channel) =>
        throw new System.NotImplementedException();

    [StatefulModel("Audio::Read", nameof(Disconnects))]
    static int NextChunk(int channel)
    {
        int index = Prove.ModelRead("cursor", channel);
        Prove.ModelWrite("cursor", channel, index + 1);
        return index == 0 ? 4096 : -1;
    }

    [Prove]
    static async System.Threading.Tasks.Task<bool> Disconnects(int channel)
    {
        int first = await Read(channel);
        int second = await Read(channel);
        Prove.CalledExactly("Audio::Read", 2);
        return first == 4096 && second == -1;
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System.Runtime.CompilerServices

module Stream =
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let read (channel: int) : int = failwith "audio adapter"

    [<StatefulModel("Orders/Stream::read", "disconnects")>]
    let next (channel: int) =
        let index = Prove.ModelRead("cursor", channel)
        Prove.ModelWrite("cursor", channel, index + 1)
        if index = 0 then 4096 else -1

    [<Prove>]
    let disconnects (channel: int) =
        let first = read channel
        let second = read channel
        Prove.CalledExactly("Orders/Stream::read", 2)
        first = 4096 && second = -1
```

Try changing the expected count to three. Both proofs fail. Changing
the second channel can also expose an independent cursor. The real service,
timing and network failures remain outside this **conditional** proof.

### Share state between two adapters

Each proof starts with every key in every named store at zero. Stores
use signed 32-bit integer keys and values. Two models share state by using
the same store name. The [ledger example](../../tests/trusted-contracts/Specs.cs)
models `Save(id, price)` with `Prove.ModelWrite("prices", id, price)`
and `Read(id)` with `Prove.ModelRead("prices", id)`. It checks that a
write to another key changes the original value only when the keys match.

For a contracted implementation, give each model just its target name and
select both with consecutive `Prove.UseContract` calls after the clauses.
A caller can use the verified guarantee and inherits the assumptions.
The model state is private to the proof of that implementation. To check
a sequence across helpers, select models for the enclosing spec instead.

Keep transitions to static methods with integer or Boolean inputs and
integer, Boolean or void results. A directly awaited task can use a model
of its result. State preconditions with `Contract.Requires` before accessing
the store. Use simple arithmetic and branches. Other calls, loops, hidden
assumptions and `OpaqueDeterministic` are unsupported in a transition.
Keep proof markers on a separate spec. For example, put `ProveFails` on
the spec that tests a bad sequence of reads, leaving the transition
marked only with `StatefulModel`.

The prover skips a `[Deterministic]` comparison that runs a stateful model.
Each run starts with an empty store, so comparing the runs would miss a
cursor advancing between calls. To check repeatability, call the adapter
twice in one proof and compare the results. The prover can still check an
independent `Ensures` under the model assumption.

### Retry a timed-out request

Suppose the first send times out and the retry succeeds. The client must
resend the **same chunk**. In a `StatefulModel` for a directly awaited
task, throw the exception you expect the caller to observe. Writes before
the throw survive, so the retry sees the previous attempt. Both attempts
count toward the call history.

This [C# spec](../../tests/trusted-contracts/Specs.cs) checks the session,
chunk and final call for every pair of integers. The [F# spec](../../tests/trusted-contracts-fsharp/Specs.fs)
checks the two sends for every chunk. Put the F# module inside `Orders`.

```csharp
using System;
using System.Threading.Tasks;

static class Streaming
{
    static Task<int> Send(int session, int chunk) => throw new NotImplementedException();
    static void Finish(int session) { }

    [StatefulModel("Streaming::Send", nameof(RetryOnTimeout))]
    static int FirstTimeout(int session, int chunk)
    {
        int attempt = Prove.ModelRead("attempt", session);
        Prove.ModelWrite("attempt", session, attempt + 1);
        if (attempt == 0) throw new TimeoutException();
        return chunk;
    }

    [Prove]
    static async Task<bool> RetryOnTimeout(int session, int chunk)
    {
        int sent;
        try { sent = await Send(session, chunk); }
        catch (TimeoutException) { sent = await Send(session, chunk); }
        Finish(session);
        Prove.CalledInSequence(Prove.Call("Streaming::Send", session, chunk),
            Prove.Call("Streaming::Send", session, chunk), Prove.Call("Streaming::Finish", session));
        return sent == chunk;
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System
open System.Runtime.CompilerServices

module Streaming =
    open System.Threading.Tasks

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let send (chunk: int) : Task<int> = raise (NotImplementedException())

    [<StatefulModel("Orders/Streaming::send", "retryOnTimeout")>]
    let firstTimeout (chunk: int) =
        let attempt = Prove.ModelRead("attempt", chunk)
        Prove.ModelWrite("attempt", chunk, attempt + 1)
        if attempt = 0 then raise (TimeoutException())
        chunk

    [<Prove>]
    let retryOnTimeout (chunk: int) = task {
        try
            let! _ = send chunk
            return false
        with :? TimeoutException ->
            let! sent = send chunk
            Prove.CalledInSequence(Prove.Call("Orders/Streaming::send", chunk), Prove.Call("Orders/Streaming::send", chunk))
            return sent = chunk
    }
```

Try sending `chunk + 1` on the retry. The C# model counts attempts per
session, so the retry succeeds and the argument check fails at position
two. The F# model counts attempts per chunk, so the new chunk times out
again and the exception escapes.

### Handle cancellation

Use a separate model that throws `TaskCanceledException()` and catch
`OperationCanceledException`. In that handler, check `CalledExactlyOnce`
for the send and `NeverCalled` for the finish. See `CancelOrSend` and
`cancelOrSend` in the fixtures above. A narrower handler that catches
only `TaskCanceledException` misses an ordinary `OperationCanceledException`.
An uncaught modeled failure refutes the spec.

These proofs are **conditional** on the selected model. Use a supported
parameterless framework exception and throw it immediately. The failure
is observed at `await` or `let!`. Check a directly awaited `Task<int>` or
`Task<bool>` in a sequential spec. C# also supports `ValueTask<int>` and
`ValueTask<bool>`. Keep handlers free of custom filters and `finally` blocks.
Actual network timing, live cancellation tokens and concurrent scheduling
remain outside the model.

### Set up responses for one proof

Use `Prove.SetupSequence` before starting the client. Each matching call
consumes one response, including a failed attempt. In this example the
first send times out, the retry must send a chunk between 1 and 100, and
the finish call returns a value computed from the session ID.

```csharp
using System;
using System.Threading.Tasks;

static class Audio
{
    static Task<bool> Connect(int session) => throw new NotImplementedException();
    static Task<int> Send(int session, int chunk) => throw new NotImplementedException();
    static Task<int> Finish(int session) => throw new NotImplementedException();

    static async Task<bool> Stream(int id)
    {
        if (!await Connect(id)) return false;
        try { await Send(id, 0); }
        catch (TimeoutException)
        {
            if (await Send(id, 1) != 200) return false;
        }
        return await Finish(id) == id + 1;
    }

    [Prove]
    static async Task<bool> StreamAudio(int sessionId)
    {
        Prove.SetupSequence(
            Prove.Call("Audio::Connect", sessionId).Returns(true),
            Prove.Call("Audio::Send", sessionId, Prove.Any<int>()).Throws<TimeoutException>(),
            Prove.Call("Audio::Send", sessionId, Prove.Between(1, 100)).Returns(200),
            Prove.Call("Audio::Finish", sessionId).Returns(sessionId + 1));
        return await Stream(sessionId);
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System
open System.Runtime.CompilerServices
open System.Threading.Tasks

module Audio =
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let send (session: int) (chunk: int) : Task<int> = raise (NotImplementedException())

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let finish (session: int) : Task<int> = raise (NotImplementedException())

    [<Prove>]
    let streamAudio (sessionId: int) = task {
        Prove.SetupSequence(
            Prove.Call("Orders/Audio::send", sessionId, Prove.Any<int>()).Throws<TimeoutException>(),
            Prove.Call("Orders/Audio::send", sessionId, Prove.Between(1, 100)).Returns(200),
            Prove.Call("Orders/Audio::finish", sessionId).Returns(sessionId + 1))
        try
            let! _ = send sessionId 0
            return false
        with :? TimeoutException ->
            let! status = send sessionId 1
            let! result = finish sessionId
            return status = 200 && result = sessionId + 1
    }
```

Put the F# module inside `Orders`. Change the retry chunk to 101 in either
example to see the argument mismatch. The prover also rejects an extra or
out-of-order call to a listed target, or a normal return with steps left.
Unlisted calls follow their usual behavior. Use `CalledInSequence` after
execution when you only want to check the history.

For repeated calls with one response, use
`Prove.Setup(Prove.Call("Database::Read", id).Returns(id + 1))`.
The argument and result expressions are evaluated once at setup time.
The target must be called at least once on every normal path.
Use the language's usual overflow rules for the expression.

To allow a range of results, write
`Prove.Setup(Prove.Call("Database::Read", id).Returns<int>(result => result > id))`
in C# or use `.Returns<int>(fun result -> result > id)` in F#.
Each invocation gets a fresh result. The proof must work for **every**
matching result. The prover also checks that a result exists for every
allowed input. For example, no `int` is greater than `int.MaxValue`.
Only exclude that input if the real caller guarantees the bound.

Declare all setups at the start of a sequential spec. Use static
methods in the proof assembly with zero to four `int` or `bool` arguments
and an `int` or `bool` result, synchronous or directly awaited as above.
Use `Prove.Any<int>()`, inclusive `Prove.Between(low, high)` or a simple
comparison such as `Prove.Matching<int>(x => x > 0)` directly in argument
positions. These matchers also work in call history checks. Setups are
proof-only assumptions reported as `callSetup`. The real service is
never contacted. Use a stateful model for responses that depend on
earlier writes.

For a synchronous retry, put the setup before the `try` block. You can
use `Matching` and `Returns` predicates on the protected call. A configured
timeout reaches the matching `catch`. A wrong argument or an impossible
return predicate still fails the proof, even with `catch (Exception)`.

The caller must still satisfy the target's `Contract.Requires` on every
call, including calls matched by `Any` and calls configured to throw.
The setup supplies the result independently of the target's `Ensures`.
Keep each matcher and response on one straight-line path. To vary a return
value, write `.Returns(flag ? 1 : 2)`. The prover skips a choice between
different call patterns or responses. It also skips a setup when the
compiler moved a precondition into an async state machine, including a
throwing guard followed by `Contract.EndContractBlock()`. For a retry
policy, [check the loop with a sequence of responses](#check-a-bounded-async-retry-loop).

#### Choose a response by argument

Use separate `Setup` calls for different inputs to the same target.
Each call must match exactly one rule. You can reuse rules in any order.
Here a client sends one chunk with an index from 0 through 100. The first
two indices get different status codes and later chunks time out.

```csharp
using System;
using System.Threading.Tasks;

static class Audio
{
    static Task<int> Send(int session, int chunk) => throw new NotImplementedException();

    [Prove]
    static async Task<bool> SendByChunk(int session, int chunk)
    {
        Prove.Assume(chunk >= 0 && chunk <= 100);
        Prove.Setup(Prove.Call("Audio::Send", session, 0).Returns(200));
        Prove.Setup(Prove.Call("Audio::Send", session, 1).Returns(202));
        Prove.Setup(Prove.Call("Audio::Send", session, Prove.Between(2, 100))
            .Throws<TimeoutException>());

        try
        {
            int status = await Send(session, chunk);
            return chunk == 0 && status == 200 || chunk == 1 && status == 202;
        }
        catch (TimeoutException) { return chunk >= 2; }
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System
open System.Runtime.CompilerServices
open System.Threading.Tasks

module Audio =
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let send (session: int) (chunk: int) : Task<int> = failwith "external"

    [<Prove>]
    let sendByChunk (session: int) (chunk: int) = task {
        Prove.Assume(chunk >= 0 && chunk <= 100)
        Prove.Setup(Prove.Call("Orders/Audio::send", session, 0).Returns(200))
        Prove.Setup(Prove.Call("Orders/Audio::send", session, 1).Returns(202))
        Prove.Setup(Prove.Call("Orders/Audio::send", session, Prove.Between(2, 100))
            .Throws<TimeoutException>())

        try
            let! status = send session chunk
            return (chunk = 0 && status = 200) || (chunk = 1 && status = 202)
        with :? TimeoutException -> return chunk >= 2
    }
```

Put the F# module inside `Orders`. Change the lower bound from 2 to 3
and the prover finds an uncovered call at chunk 2. Change it to 1 and
the rules overlap. Look for `overlapping arguments` in the counterexample.
The prover checks for overlaps across the full argument
types when you declare the rules, even for values the client never sends.
A wildcard also overlaps every more specific rule for that argument.

The client must call the target on every normal path. Each rule must match
on at least one feasible path. A rule that can never match leaves the
check unresolved. Each declaration contributes a `callSetup` assumption.
Use `SetupSequence` for a target whose responses depend on call order.
Keep that target out of separate `Setup` declarations in the same proof.

#### Compute a response from the call arguments

Pass a function to `Returns` to compute a fresh value from the arguments
of **each matching call**. Here the same setup handles two different IDs.

```csharp
using System;

static class Database
{
    static int Read(int id) => throw new NotImplementedException();

    [Prove]
    static bool NextId(int n)
    {
        Prove.Setup(Prove.Call("Database::Read", Prove.Any<int>())
            .Returns((int id) => id + 1));

        int first = Read(n);
        int second = Read(n + 1);
        return first == n + 1 && second == n + 2;
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System.Runtime.CompilerServices

module Database =
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let read (id: int) : int = failwith "external"

    [<Prove>]
    let nextId (n: int) =
        Prove.Setup(Prove.Call("Orders/Database::read", Prove.Any<int>())
            .Returns<int, int>(fun id -> id + 1))

        let first = read n
        let second = read (n + 1)
        first = n + 1 && second = n + 2
```

Put the F# module inside `Orders`. Try claiming that the two reads are
equal. At `n = 0`, the first read returns 1 and the second returns 2.
With unchecked arithmetic, `id + 1` wraps at `int.MaxValue`, so a claim
that the result always exceeds the input fails at that boundary.

The callback accepts one to four arguments. Include every parameter in
declaration order, even those matched by literals or ranges. For example,
`.Returns((int session, int chunk) => chunk * 2)` computes a response
from the actual chunk. This works in `SetupSequence` too.
For a directly awaited task, return the scalar value inside the task.
Use simple scalar expressions such as arithmetic, comparisons and
conditional expressions. The prover skips callbacks with calls, writes
to captured state or unsupported operations.

For a single input with a Boolean result, specify both types explicitly.
For example, `.Returns<int, bool>(id => id > 0)` computes a Boolean from
the supplied ID. The existing `.Returns<int>(result => result > 0)`
allows any positive integer result. In F#, the corresponding forms are
`.Returns<int, bool>(fun id -> id > 0)` and `.Returns<int>(fun result -> result > 0)`.

#### Throw on selected arguments

Use `ThrowsWhen` when a service rejects some inputs. This setup throws
`ArgumentException` for negative IDs and returns the next ID otherwise.
The proof checks which inputs reach the handler as well as the value
returned on success.

```csharp
using System;

static class Database
{
    static int Read(int id) => throw new NotImplementedException();

    [Prove]
    static bool ReadOrThrow(int n)
    {
        Prove.Setup(Prove.Call("Database::Read", Prove.Any<int>())
            .ThrowsWhen<ArgumentException>(id => id < 0)
            .Returns((int id) => id + 1));

        try
        {
            int value = Read(n);
            return n >= 0 && value == n + 1;
        }
        catch (ArgumentException) { return n < 0; }
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System
open System.Runtime.CompilerServices

module Database =
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let read (id: int) : int = failwith "external"

    [<Prove>]
    let readOrThrow (n: int) =
        Prove.Setup(Prove.Call("Orders/Database::read", Prove.Any<int>())
            .ThrowsWhen<ArgumentException>(fun id -> id < 0)
            .Returns<int, int>(fun id -> id + 1))
        try
            let value = read n
            n >= 0 && value = n + 1
        with :? ArgumentException -> n < 0
```

Put the F# module inside `Orders`. Change just the handler to catch
`TimeoutException`. A negative ID now lets `ArgumentException` escape,
so the proof fails.

Chain one `ThrowsWhen` directly before `Returns`. After checking the target's
preconditions and matching its arguments, the prover evaluates the condition
on the actual arguments of each call. Only the successful path uses the
return value, callback or result constraint. Both outcomes consume one
`SetupSequence` step. For a directly awaited call the exception reaches
the handler at `await` or `let!`. The proof remains conditional on `callSetup`.

The short form accepts one to four integer arguments. For a target with
a Boolean parameter, supply all the argument types after the exception type,
as in `.ThrowsWhen<OperationCanceledException, int, bool>((id, stop) => id < 0 || stop)`.
Use the same pure scalar expressions as for return callbacks. To throw on
every matching call, use `.Throws<TimeoutException>()` alone.

#### Check a bounded async retry loop

This client sends the same chunk up to three times. A timeout triggers a
retry. The spec makes the first two attempts time out and the third succeed.
It checks both the result and the number of attempts. The sequence checks
the chunk on each attempt.

```csharp
using System;
using System.Threading.Tasks;

static class Audio
{
    static Task<bool> Send(int chunk) => throw new NotImplementedException();

    static async Task<bool> Retry(int chunk)
    {
        for (int attempt = 0; attempt < 3; attempt++)
        {
            try { return await Send(chunk); }
            catch (TimeoutException) { }
        }
        return false;
    }

    [Prove]
    static async Task<bool> ThirdAttempt(int chunk)
    {
        Prove.SetupSequence(
            Prove.Call("Audio::Send", chunk).Throws<TimeoutException>(),
            Prove.Call("Audio::Send", chunk).Throws<TimeoutException>(),
            Prove.Call("Audio::Send", chunk).Returns(true));
        bool sent = await Retry(chunk);
        Prove.CalledExactly("Audio::Send", 3);
        return sent;
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System
open System.Runtime.CompilerServices
open System.Threading.Tasks

module Audio =
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let send (chunk: int) : Task<bool> = failwith "external"

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let retry chunk = task {
        let mutable attempts = 0
        let mutable finished = false
        let mutable sent = false
        while attempts < 3 && not finished do
            attempts <- attempts + 1
            try
                let! result = send chunk
                sent <- result
                finished <- true
            with :? TimeoutException -> ()
        return sent
    }

    [<Prove>]
    let thirdAttempt (chunk: int) = task {
        Prove.SetupSequence(
            Prove.Call("Orders/Audio::send", chunk).Throws<TimeoutException>(),
            Prove.Call("Orders/Audio::send", chunk).Throws<TimeoutException>(),
            Prove.Call("Orders/Audio::send", chunk).Returns(true))
        let! sent = retry chunk
        Prove.CalledExactly("Orders/Audio::send", 3)
        return sent
    }
```

Put the F# module inside `Orders`. Change the loop limit to 2 in either
example. The proof fails because the successful third response goes unused.
For an early success check, use one successful response and require exactly
one call. For exhaustion, configure three timeouts and check that the client
returns false without a fourth call. Each proof is conditional on its setup.

For managed tasks with call tracking or stateful models, the prover follows
each iteration, including in supported directly awaited helpers. It keeps
the call history, sequence position and model writes across attempts.
Recheck shared mutable fields after an await, even if the helper wrote
them immediately before returning. Use the returned value when you need
the result of that particular attempt. A private F# counter can
survive a suspension when the prover can establish that its reference cell
stays inside the task.

The limit is **32 taken backward branches per path in each task invocation**.
Several loops in the same method share the limit. A feasible path beyond it
leaves the proof unresolved. The prover also skips `Prove.Invariant` in
tracked async loops. Keep the real input domain and check the reported
verdict before relying on the result.

### Check call counts and ordering

Place checks directly in the proof after the operations you want to count.
They inspect the calls so far on each path, including through supported
helpers. Put a check before each return that needs it.

| Check | Required on each path that reaches it |
| --- | --- |
| `Prove.CalledExactlyOnce("Ledger::Pay")` | One payment |
| `Prove.CalledExactly("Ledger::Read", 2)` | Exactly two reads |
| `Prove.NeverCalled("Ledger::Refund")` | No refunds |
| `Prove.CalledBefore("Ledger::Pay", "Ledger::Ship")` | Both occur and every payment precedes every shipment |
| `Prove.CalledInSequence("Ledger::Pay", "Ledger::Ship")` | Exactly one payment followed by exactly one shipment |

Use literal names of static methods in the proof assembly. Include the
namespace and use the full compiled signature for overloads. The count
refers to compiled calls. When an `AssumeContract` witness supplies the
result, the call still counts toward the original target. Calling the
witness directly does not count toward that target. Directly awaited
F# helpers returning `Task<Result<_,_>>` count when the prover follows
their bodies. Keep F# adapter calls visible with
`MethodImplOptions.NoInlining`. Check an absence claim by introducing
an unwanted call and verifying that the check fails. A misspelled target
or an unreachable check leaves the proof unresolved. Use these checks
for sequential code. Concurrent schedules, indirect callbacks and loop
induction require separate treatment.

Keep observed calls and state transitions out of `Requires` and `Ensures`,
including helpers they call. Contract evaluation can disappear from a
runtime build. The prover skips these effects in clauses. It also skips
a check when an awaited helper or virtual call could hide an effect that
it cannot follow. For an outside task, model the directly awaited call.

### Check call arguments

A payment count can be correct even when the wrong customer gets charged.
Combine `CalledExactlyOnce` with `CalledWith` to check both the count and
the values sent to the bank. In F#, put the module inside `Orders`.

```csharp
static class Bank
{
    static void Charge(int customer, int amount) { }

    static void Checkout(int customer, int amount) => Charge(customer, amount);

    [Prove]
    static bool CorrectPayment(int customer, int amount)
    {
        Checkout(customer, amount);
        Prove.CalledExactlyOnce("Bank::Charge");
        Prove.CalledWith("Bank::Charge", customer, amount);
        return true;
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System.Runtime.CompilerServices

module Bank =
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let charge (customer: int) (amount: int) = ()

    let checkout customer amount = charge customer amount

    [<Prove>]
    let correctPayment (customer: int) (amount: int) =
        checkout customer amount
        Prove.CalledExactlyOnce("Orders/Bank::charge")
        Prove.CalledWith("Orders/Bank::charge", customer, amount)
        true
```

Swap the arguments inside the checkout helper. The count still passes,
but the prover finds a customer and amount that differ.

| Check | Requirement | When there were no calls |
| --- | --- | --- |
| `CalledWith` | At least one call matches every argument | Fails |
| `AlwaysCalledWith` | At least one call occurred and every call matches | Fails |
| `NeverCalledWith` | No call matches every argument | Passes |

Supply all parameters in order, from one to four `int` or `bool` values.
The types must match the target signature. You can use expressions such as
`amount + tax`. Each check compares the values at the time of each call
with the expected values at the check. A customer from one call and an
amount from a different call cannot satisfy a single match. Use
`AlwaysCalledWith` to enforce the same arguments across retries.

Keep expected values free of side effects. For example, if reading
`cart.Price` can change state, read it into a local before the check.
The exporter removes the marker and leaves the local initializer in
place. For portable C# and F# exports, use literals, parameters or local
values for the expected arguments. In F#, even a bare name like `Price`
can invoke a getter through `open type`. In C#, the exporter assumes
overflow checks are enabled when scanning a file, so move arithmetic
such as `n + 1` into a local too.

### Check an exact call sequence

Suppose a speech client must send two chunks before it finishes. A count
alone would miss a client that finishes between chunks. List each expected
call in order, repeating the name for each chunk.

```csharp
static class Session
{
    static void Send() { }
    static void Finish() { }

    [Prove]
    static bool Delivered()
    {
        Send();
        Send();
        Finish();
        Prove.CalledInSequence("Session::Send", "Session::Send", "Session::Finish");
        return true;
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System.Runtime.CompilerServices

module Stream =
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let send () = ()
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let finish () = ()

    [<Prove>]
    let delivered () =
        send ()
        send ()
        finish ()
        Prove.CalledInSequence("Orders/Stream::send", "Orders/Stream::send", "Orders/Stream::finish")
        true
```

Put the F# module inside `Orders`. Move the finish call between the two
sends to see the failure. An extra send or a missing finish also fails.
You can replace the example calls with a call to your own streaming helper.

Each check looks back to the start of the proof and counts only the
methods it lists. Logging between sends is fine. To forbid a separate
operation such as cancellation, add `Prove.NeverCalled` for that method.
Earlier checks do not reset the history. Pass one or more literal names
directly to the check. If the expected order depends on a branch, put a
check on each branch. Combine the sequence with [argument checks](#check-call-arguments)
and separate assertions about the service's response.

### Match arguments in call order

Two sends can have the right count and still deliver the chunks backwards.
Use `Prove.Call` inside `Prove.CalledInSequence` to match each invocation's
arguments. Here the adapter must receive chunk 0 before chunk 1, both
for the session that was just opened.

```csharp
static class Audio
{
    static void Connect(int sessionId) { }
    static void Send(int sessionId, int chunk) { }
    static void Finish(int sessionId) { }

    [Prove]
    static bool StreamChunks(int sessionId)
    {
        Connect(sessionId);
        Send(sessionId, 0);
        Send(sessionId, 1);
        Finish(sessionId);

        Prove.CalledInSequence(
            Prove.Call("Audio::Connect", sessionId),
            Prove.Call("Audio::Send", sessionId, 0),
            Prove.Call("Audio::Send", sessionId, 1),
            Prove.Call("Audio::Finish", sessionId));
        return true;
    }
}
```

<div class="fs-alt"></div>

```fsharp
module Audio

open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let connect (sessionId: int) = ()
[<MethodImpl(MethodImplOptions.NoInlining)>]
let send (sessionId: int) (chunk: int) = ()
[<MethodImpl(MethodImplOptions.NoInlining)>]
let finish (sessionId: int) = ()

[<Prove>]
let streamChunks (sessionId: int) =
    connect sessionId
    send sessionId 0
    send sessionId 1
    finish sessionId

    Prove.CalledInSequence(
        Prove.Call("Audio::connect", sessionId),
        Prove.Call("Audio::send", sessionId, 0),
        Prove.Call("Audio::send", sessionId, 1),
        Prove.Call("Audio::finish", sessionId))
    true
```

Try sending chunk 0 twice. The second send fails at position 3, counting
the connection as position 1. Separate `CalledWith` checks would also catch
the missing chunk, but would accept the two chunks in reverse order.

Each `Prove.Call` takes a literal target and all its arguments, from one to
four `int` or `bool` values. A plain target name in the same sequence
checks only the method at that position. Use a plain name for a method with
no parameters. Write each step directly inside the sequence.

Each `Prove.Call` captures its expected values as they are evaluated.
The prover checks the sequence only when execution reaches
`CalledInSequence`. If a later argument throws and you catch the
exception, earlier steps make no assertions on that path.

The prover captures arguments when the adapter is invoked. This also works
across supported sequential `await` and `let!` calls. The order concerns
invocations in the proof. It makes no claim about network delivery or the
completion order of concurrent tasks.

## When the same input gives the same result

Two calls can return different results, even for equal arguments. Add
[`OpaqueDeterministic`](../reference/fsharp.md#opaque-deterministic-helpers) if the real method always gives the same answer:

```csharp
static class Rates
{
    public static int Rate(int region) => (int)Math.Tan(region);

    [AssumeContract("Rates::Rate"), OpaqueDeterministic]
    static int TrustedRate(int region)
    {
        Contract.Ensures(Contract.Result<int>() >= 1);
        return 1;
    }

    [Prove]
    static bool SameRate(int region) => Rate(region) == Rate(region);
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

module Rates =
    [<NoCompilerInlining>]
    let rate (region: int) = int (System.Math.Tan(float region))

    [<AssumeContract("Rates::rate"); OpaqueDeterministic>]
    let trustedRate (region: int) =
        Contract.Ensures(Contract.Result<int>() >= 1)
        1

    [<Prove>]
    let sameRate region = rate region = rate region
```

## Check call sites across an await

```csharp
[Prove]
public async Task Recheck()
{
    while (stock > 0)
    {
        if (await Send() && stock > 0)
            Save(stock);
    }
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Member of the client with stock, Send and Save"
    [<Prove>]
    member this.Recheck() = task {
        while stock > 0 do
            let! sent = this.Send()
            if sent && stock > 0 then this.Save(stock)
    }
```

In the [C# test](../../tests/trusted-contracts/Specs.cs), `Save` requires a
positive quantity. Another operation could set `stock` to zero while `Send`
runs. The second test proves the call safe. Remove it and `StaleLoop` reports
a broken `Requires` in the generated `MoveNext`. See the same check in
[an F# task expression](../../tests/trusted-contracts-fsharp/Specs.fs).

Mark the async method itself with `[Prove]` or `[<Prove>]`. The check follows
normal resumptions. It allows any result from a directly awaited outside task
and forgets facts about mutable memory across that call. It also forgets them
at `Task.Yield()`. A field that cannot hold null, such as one holding an F#
record, still cannot after the await. Neither the method nor its checked
helpers may store null in it. A reported violation describes a possible change
to shared state. Use [concurrency checks](../concurrency.md) to test a specific
set of writers. A Boolean task must also return true.

A class may hold a field the prover has no model for, such as a `Queue<T>`,
a client or an F# function. Methods that leave it alone are checked as usual.
An async method marked for this check can also call `Enqueue`, `Dequeue` and
`Count` on a queue field and assign through a dictionary field's indexer. The
contents stay unknown, so `Dequeue` can return any element, including null
for an F# field of type `Queue<Stock | null>`. In C#, `Dequeue` needs a queue
of value types.

Repeated reads of the same queue's `Count` agree until an await or a call
that may change the queue. This includes `Enqueue` and `Dequeue` through
another reference to the same queue. The prover also forgets `Count` at
every loop test, including the first, even without an await.
Check `Count` in the loop condition or inside the body before relying on it.

The proof is conditional on calls such as `Dequeue` and dictionary assignment
returning normally. A dictionary comparer can change shared state even on
success. Recheck mutable fields after assigning through the indexer. An
awaited result can also refer to an object passed to the call.

Use a Release build. The method returns `Task` or `Task<T>`. Only the result
of a `Task<bool>` is checked. Use direct awaits and keep the caller free
of contract blocks and mutable static inputs. For user exception handlers,
use a [stateful task model](#retry-a-timed-out-request) or
[configure responses for a retry loop](#check-a-bounded-async-retry-loop).
For tasks without call tracking or stateful models, a single while loop can change shared fields, create objects and carry a
Boolean, `int`, `uint`, `long` or `ulong` into the next iteration. By default,
a changing local can take any value of its type at the next test.
The prover skips a loop if it carries
a changing object or an F# reference cell holding a
record, creates arrays or F# choices, or has more complex control flow.
Custom awaiters can be skipped too. The check makes no claim about
termination or unmodeled task failures.

### Remember a local across iterations

```csharp no-check reason="Checked by tests/proof-coverage.py in the async loop sample"
[Prove]
static async Task<bool> Correct(int n, bool stop)
{
    bool close = false;
    while (n > 0 && !close)
    {
        Prove.Invariant(!close || stop);
        await Task.FromResult(1);
        if (stop) close = true;
    }
    return n <= 0 || stop;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Checked by tests/proof-coverage.py in the task loop sample"
[<Prove>]
let correctInvariant (n: int) (stop: bool) = task {
    let mutable close = false
    while n > 0 && not close do
        Prove.Invariant(not close || stop)
        let! _ = Task.FromResult 1
        if stop then
            close <- true
    return n <= 0 || stop
}
```

When `n = 1` and `stop` is false, the loop never exits. Without the
invariant, the prover can imagine that `close` became true. The invariant
rules out that state. It holds initially because `close` is false, and only
the `stop` branch sets `close` to true. Remove that guard and the prover
reports `loop invariant is not preserved`.

Put one or more `Prove.Invariant` calls first in the body of a `while` with
a read-only test. The prover checks them before the first test, even for
zero iterations, and on every path back to the test. It assumes them when
checking the next iteration and the exit. Use local scalar values and
arguments. A private F# reference cell can hold a mutable local, but
passing the cell to another method can prevent the proof. Recheck shared
fields after an await. These task checks do not require `Prove.Decreases`.

## Describe the outside call

```csharp
[AssumeContract("Client::Send")]
static int Send(int n)
{
    Contract.Requires(n >= 0);
    Contract.Ensures(Contract.Result<int>() >= n);
    return n;
}
```

<div class="fs-alt"></div>

```fsharp
open System.Diagnostics.Contracts

[<AssumeContract("Client::Send")>]
let send (n: int) =
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() >= n)
    n
```

Here `Client.Send(1)` returns a `Task<int>`. Its awaited value must be at
least one, so the [caller](../../tests/trusted-contracts/Specs.cs) can pass
it to `Record`. The proof depends on the service honoring that promise.
A call with −1 fails the precondition before the await. The argument is a
snapshot. As the tests `Snapshot` and `SharedField` show, the promise covers
the quantity passed to the service. A field read again after the await may
have changed.

### Include the namespace

If `Client` is in `Shop.Orders`, write
`[AssumeContract("Shop.Orders.Client::Send")]` even when the contract is
in the same namespace. For a method returning `Task<bool>`, the contract
method returns `bool`.

If you write `Client::Send` and only the namespaced method matches, the
prover suggests the full name and skips the contract. A caller can still
prove without checking the contract's `Requires`. Look for warning
`PROVE012` at the call, even with `--only Caller`. Check the suggested name,
correct the attribute and rerun both checks. In the
[C# tests](../../tests/trusted-contracts/Specs.cs), `CheckedCaller` uses a
fully qualified contract and fails its precondition at `n = 0`.

## Rules for trusted contracts

- **Names.** Use the compiled name, `Type::Method`. Add the namespace if there
  is one. A nested type or F# submodule uses `/`, as in
  `Orders/External::score`. A property is its getter, such as
  `System.Environment::get_ProcessorCount`. The parameters and result select
  the overload.
- **Methods.** Write a static, non-generic contract. For an instance call,
  put the receiver first, as in `Read(Client client, int n)`. For a closed
  generic method, name the type arguments as in `Client::Echo<Int32>`. The
  compiled call must be present. Ambiguous matches are skipped.
- **Types.** In addition to strings, Booleans, characters, integers and enums,
  use supported records, unions, options and F# results. A contract can
  also take a supported [F# map](../reference/collections.md#f-map-and-set)
  as a parameter. Its body must still satisfy the postcondition for every
  allowed map. See the
  [F# examples](../../tests/trusted-contracts-fsharp/Specs.fs). Keep
  `OpaqueDeterministic` contracts on scalar inputs and outputs.
- **Tasks.** State the contract on the result of a directly awaited `Task<T>`
  or a directly awaited C# `ValueTask<T>`.
  Synchronous specs can immediately read `.Result` or
  `.GetAwaiter().GetResult()` on `Task<T>` and `ValueTask<T>`. Timing probes
  such as `IsCompleted` are unsupported.
- **What else is trusted.** The method is taken to return normally and change
  nothing the spec can see. In a [`NoThrow`](exceptions.md#checking-for-exceptions),
  `NoAlloc` or `NoOverflow` method, the contract needs the same attribute.
  `Throws` and `MustThrow` aren't accepted.
- **One default per target signature and one override per spec.** Duplicate
  contracts within a scope leave that selection unresolved.
- **Assumptions.** The body can't rely on an `Assume`, even one in a helper. It
  would leave out the inputs where the contract is impossible. State the
  restriction as a `Requires` instead.
- **Callbacks.** You can't pass the real method as a callback, as in
  `values.All(External.IsValid)`. A spec that does is skipped.
- **`CONTRACTS_FULL`.** Without it the compiler removes the clauses, and specs
  that use the contract are skipped. See [how to set it](../specs.md#set-up-contracts).
- **F# inlining.** A Release build copies a small F# function into its callers,
  so there is no call left to match. Put
  `[<MethodImpl(MethodImplOptions.NoInlining)>]` on a target in your own code.
- **Workflows.** `StateMachine` and `Reachable` can use trusted calls. The
  verdict is conditional. A witness describes a history permitted by the
  clauses. A real service may choose different results.
- **Mutations.** `--mutate` and `--mutate-contracts` can use a proof that
  depends on a trusted contract. Read the [conditions on each
  result](../reference/reports.md#changes-to-an-implementation), including
  contracts used indirectly.

## Approve a reviewed contract

Add `[Trusted]` to the method carrying `[AssumeContract]` in C#, or put
`Trusted` alongside `AssumeContract` in the F# attribute list. This approves
that witness for callers in the assembly. Each caller must still satisfy
its preconditions.

For a [shared policy](assumptions.md#approve-external-contracts), use the
external method's signature from the report. Your project can approve the
target even when a referenced library supplies the witness. A `[Trusted]`
marker on the library's witness stays local to the library.

In the [contract tests](../../tests/trusted-contracts/Specs.cs),
`Trusted::Pick` describes `Scoring::Pick`. The following
`dotnet-prove.json` approves the integer overload.

```json
{
  "trust": [
    {
      "type": "Scoring",
      "members": "Pick(Int32)Int32",
      "contracts": ["AssumeContract"]
    }
  ]
}
```

Run the following from the directory containing the test DLL and policy.

```sh
dotnet prove Specs.dll --only ThroughContract --require-trusted
```

`ThroughContract` uses `Pick` through `Discount`. The CLI accepts the proof
and JSON still records the dependency. The contract allows any result from
zero through `count - 1`. The stronger claim in `TooStrong` that the result
is always zero still fails.

### Allow a witness for one run

Use [`--require-unconditional`](../cli.md#handle-code-the-prover-cant-follow) to fail any proof that relies on a
trusted contract. To accept just the reviewed witnesses in a CI run, name
each one as it appears in the report. For example, this command allows
`Trusted::Pick` through a chain of calls in the
[trusted contract tests](../../tests/trusted-contracts/Specs.cs).

```sh
dotnet prove Specs.dll --only ThroughContract --require-unconditional --allow-assumption Trusted::Pick
```

Use the witness name, including its namespace, without the parameter list.
The name covers all overloads with that name. Repeat the flag to allow another
witness. A proof that relies only on allowed contracts still has status
`conditional` and retains its assumptions in JSON. Another trusted contract,
an unverified `Assume`, an opaque helper or a shim still fails the check.
Unused names produce a warning on standard error.
