#nullable enable
using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Threading.Tasks;

enum Tier { Basic, Gold }

// Stands for code the prover cannot read, such as a remote call.
static class Scoring
{
    static readonly Dictionary<string, double> weights = new();

    public static int Score(string customer, Tier tier) =>
        (int)(Math.Sin(weights[customer]) * 100) + (int)tier;
    public static int Score(string customer) => Score(customer, Tier.Basic);
    public static int Pick(int count) => Random.Shared.Next(count);
    public static int Rate(int region) => (int)Math.Tan(region);
    public static int Broken(int n) => (int)Math.Tan(n);
    public static int Partial(int n) => (int)Math.Tan(n);
    public static int Circular(int n) => (int)Math.Tan(n);
    public static int Twice(int n) => (int)Math.Tan(n);
    public static int Unstated(int n) => (int)Math.Tan(n);
    public static int Leaky(int n) => (int)Math.Tan(n);
    public static int Loose(int n) => (int)Math.Tan(n);
    public static int Hidden(int n) => (int)Math.Tan(n);
    public static int Deep(int n) => (int)Math.Tan(n);
    public static bool Flag(int n) => Math.Tan(n) > 0;
    public static int Ended(int n) => (int)Math.Tan(n);
    public static int Instance(int n) => (int)Math.Tan(n);
    public static bool Valid(int n) => Math.Tan(n) > 0;
    public static string? Code(int n) => Math.Tan(n).ToString();
}

class Trusted
{
    [AssumeContract("Scoring::Score")]
    static int Score(string customer, Tier tier)
    {
        Contract.Requires(customer.Length > 0);
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 100);
        return 0;
    }

    [AssumeContract("Scoring::Pick"), NoThrow]
    static int Pick(int count)
    {
        Contract.Requires(count > 0);
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() < count);
        return 0;
    }

    // The same region always gets the same rate.
    [AssumeContract("Scoring::Rate"), OpaqueDeterministic]
    static int Rate(int region)
    {
        Contract.Ensures(Contract.Result<int>() >= 1);
        return 1;
    }

    [AssumeContract("Scoring::Code")]
    static string? Code(int n)
    {
        Contract.Ensures(Contract.Result<string?>() != null && Contract.Result<string>().Length == 2);
        return "ok";
    }

    // The placeholder returns 7, which the contract does not promise.
    [AssumeContract("Scoring::Leaky")]
    static int Leaky(int n)
    {
        Contract.Ensures(Contract.Result<int>() > 0);
        return 7;
    }

    // No result can satisfy this.
    [AssumeContract("Scoring::Broken"), ProveFails("breaks its Ensures")]
    static int Broken(int n)
    {
        Contract.Ensures(Contract.Result<int>() > n);
        Contract.Ensures(Contract.Result<int>() < n);
        return n;
    }

    // Possible for most inputs, but not for the largest one.
    [AssumeContract("Scoring::Partial"), ProveFails("breaks its Ensures")]
    static int Partial(int n)
    {
        Contract.Ensures(Contract.Result<int>() > n);
        return n == int.MaxValue ? n : n + 1;
    }

    // An Assume would leave out the inputs where the contract is impossible.
    [AssumeContract("Scoring::Hidden"), ProveFails("skipped: [AssumeContract] Trusted::Hidden must hold without the Assume in Trusted::Hidden")]
    static int Hidden(int n)
    {
        Contract.Ensures(Contract.Result<int>() > n);
        Prove.Assume(n < int.MaxValue);
        return n + 1;
    }

    static int Next(int n)
    {
        Contract.Ensures(Contract.Result<int>() > n);
        Prove.Assume(n < int.MaxValue);
        return n + 1;
    }

    [AssumeContract("Scoring::Deep"), ProveFails("skipped: [AssumeContract] Trusted::Deep must hold without the Assume in Trusted::Next")]
    static int Deep(int n)
    {
        Contract.Ensures(Contract.Result<int>() > n);
        return Next(n);
    }

    // It is not a Boolean spec that states its own inputs.
    [AssumeContract("Scoring::Flag"), ProveFails("skipped: [AssumeContract] Trusted::Flag must hold without the Assume in Trusted::Flag")]
    static bool Flag(int n)
    {
        Contract.Ensures(Contract.Result<bool>() && n > 0);
        Prove.Assume(n > 0);
        return true;
    }

    [AssumeContract("Scoring::Ended"), ProveFails("skipped: [AssumeContract] Trusted::Ended has no Contract.Requires or Contract.Ensures")]
    static int Ended(int n)
    {
        Contract.EndContractBlock();
        return 0;
    }

    [AssumeContract("Scoring::Instance"), ProveFails("skipped: [AssumeContract] needs a static method")]
    int Instance(int n) { Contract.Ensures(Contract.Result<int>() > 0); return 1; }

    [AssumeContract("Scoring::Valid")]
    static bool Valid(int n) { Contract.Requires(n >= 0); return true; }

    // Its placeholder may not assume what it has to show.
    [AssumeContract("Scoring::Circular"), ProveFails("no Prove.Decreases")]
    static int Circular(int n)
    {
        Contract.Ensures(Contract.Result<int>() > n && Contract.Result<int>() < n);
        return Scoring.Circular(n);
    }

    [AssumeContract("Scoring::Twice"), ProveFails("skipped: [AssumeContract] found more than one contract")]
    static int First(int n) { Contract.Ensures(Contract.Result<int>() > 0); return 1; }

    [AssumeContract("Scoring::Twice"), ProveFails("skipped: [AssumeContract] found more than one contract")]
    static int Second(int n) { Contract.Ensures(Contract.Result<int>() < 0); return -1; }

    [AssumeContract("Scoring::Unstated"), ProveFails("skipped: [AssumeContract] Trusted::Unstated has no Contract.Requires or Contract.Ensures")]
    static int Unstated(int n) => 0;

    [AssumeContract("Scoring::Scoer"), ProveFails("skipped: [AssumeContract] cannot find another method Scoring::Scoer matching Trusted::Typo(Int32)Int32")]
    static int Typo(int n) { Contract.Ensures(Contract.Result<int>() > 0); return 1; }

    [AssumeContract("Scoring::Loose"), ProveFails("skipped: [AssumeContract] cannot model")]
    static double Loose(double n) { Contract.Ensures(Contract.Result<double>() > 0); return 1; }

    // Framework methods work too.
    [AssumeContract("System.Environment::get_ProcessorCount")]
    static int Processors() { Contract.Ensures(Contract.Result<int>() >= 1); return 1; }
}

static class Specs
{
    [Prove]
    static bool InRange(string customer, Tier tier)
    {
        Contract.Requires(customer.Length > 0);
        return Scoring.Score(customer, tier) is >= 0 and <= 100;
    }

    [ProveFails("breaks the Requires of Trusted::Score")]
    static bool EmptyCustomer(string customer) => Scoring.Score(customer, Tier.Gold) >= 0;

    [ProveFails("returns false")]
    static bool TooStrong(int count) => count <= 0 || Scoring.Pick(count) == 0;

    // Each call can give a new result unless the contract says otherwise.
    [ProveFails("returns false")]
    static bool PicksDiffer(int count) => count <= 0 || Scoring.Pick(count) == Scoring.Pick(count);

    [Prove]
    static bool RatesAgree(int region) => Scoring.Rate(region) == Scoring.Rate(region) && Scoring.Rate(region) > 0;

    [ProveFails("returns false")]
    static bool RatesIgnoreRegion(int a, int b) => Scoring.Rate(a) == Scoring.Rate(b);

    [Prove]
    static bool CodeHasTwoLetters(int n) => Scoring.Code(n)!.Length == 2;

    [ProveFails("returns false")]
    static bool PlaceholderStaysPrivate(int n) => Scoring.Leaky(n) == 7;

    [Prove]
    static bool Framework() => Environment.ProcessorCount > 0;

    [NoThrow]
    static int PickSafely(int count) => count > 0 ? Scoring.Pick(count) : 0;

    // A checked method in between passes the assumption on.
    static int Discount(int count)
    {
        Contract.Requires(count > 0);
        Contract.Ensures(Contract.Result<int>() < count);
        return Scoring.Pick(count);
    }

    [Prove]
    static bool ThroughContract(int count) => count <= 0 || Discount(count) < count;

    [Prove]
    static bool InLoop(int count)
    {
        Contract.Requires(count > 0);
        int total = 0;
        for (int i = 0; i < 3; i++) total += Scoring.Pick(count) >= 0 ? 1 : 0;
        return total == 3;
    }

    // A contract that may be impossible proves nothing.
    [ProveFails("relies on the contract of Trusted::Broken, which is not proved")]
    static bool FromBroken(int n) => Scoring.Broken(n) == 42;

    [ProveFails("relies on the contract of Trusted::Partial, which is not proved")]
    static bool FromPartial(int n) => Scoring.Partial(n) > n;

    [ProveFails("relies on the contract of Trusted::Circular, which is not proved")]
    static bool FromCircular(int n) => Scoring.Circular(n) == 42;

    [ProveFails("skipped: [AssumeContract] found more than one contract")]
    static bool FromTwo(int n) => Scoring.Twice(n) != 0;

    [ProveFails("skipped: [AssumeContract] Trusted::Unstated has no")]
    static bool FromUnstated(int n) => Scoring.Unstated(n) == 0;

    [ProveFails("relies on the contract of Trusted::Hidden, which is not proved")]
    static bool FromHidden(int n) => Scoring.Hidden(n) > n;

    [ProveFails("relies on the contract of Trusted::Deep, which is not proved")]
    static bool FromDeep(int n) => Scoring.Deep(n) > n;

    [ProveFails("relies on the contract of Trusted::Flag, which is not proved")]
    static bool FromFlag(int n) => Scoring.Flag(n) && n > 0;

    [ProveFails("skipped: [AssumeContract] Trusted::Ended has no")]
    static bool FromEnded(int n) => Scoring.Ended(n) == 0;

    [ProveFails("skipped: [AssumeContract] needs a static method")]
    static bool FromInstance(int n) => Scoring.Instance(n) > 0;

    // A callback would run the placeholder, which always returns true.
    [ProveFails("skipped: [AssumeContract] cannot use Trusted::Valid as a callback")]
    static bool AsPredicate() => Contract.ForAll(0, 3, new Predicate<int>(Scoring.Valid));

    [ProveFails("skipped: [AssumeContract] cannot use Trusted::Valid as a callback")]
    static bool AsFilter(int[] values)
    {
        Contract.Requires(values != null);
        return values.All(new Func<int, bool>(Scoring.Valid));
    }

    // The other overload has no contract, so its body is still read.
    [ProveFails("skipped: the static constructor of Scoring")]
    static bool OtherOverload(string customer) => Scoring.Score(customer) >= 0;
}

sealed class Client
{
    public int Offset = 0;
    public int Read(int n) => throw new NotImplementedException();
    public static T Echo<T>(T value) => throw new NotImplementedException();
    public static System.Threading.Tasks.Task<T> Load<T>(T value) => throw new NotImplementedException();
    public static System.Threading.Tasks.Task<int> Send(int n) => throw new NotImplementedException();
    public static System.Threading.Tasks.ValueTask<int> Fetch() => throw new NotImplementedException();
    public static bool Allow() => throw new NotImplementedException();
}

static class Service
{
    [AssumeContract("Client::Read")]
    static int Read(Client client, int n)
    {
        Contract.Ensures(Contract.Result<int>() == n + client.Offset);
        return n + client.Offset;
    }

    [AssumeContract("Client::Echo<Int32>")]
    static int Echo(int value)
    {
        Contract.Ensures(Contract.Result<int>() == value);
        return value;
    }

    [AssumeContract("Client::Load<Int32>")]
    static int Load(int value)
    {
        Contract.Ensures(Contract.Result<int>() == value);
        return value;
    }

    [Prove]
    static bool ClosedTask(int value) => Client.Load(value).Result == value;

    [AssumeContract("Client::Send")]
    static int Send(int n)
    {
        Contract.Requires(n >= 0);
        Contract.Ensures(Contract.Result<int>() >= n);
        return n;
    }

    [AssumeContract("Client::Fetch")]
    static int Fetch()
    {
        Contract.Ensures(Contract.Result<int>() > 0);
        return 1;
    }

    [AssumeContract("Client::Allow")]
    static bool Allow()
    {
        Contract.Ensures(Contract.Result<bool>());
        return true;
    }

    [Prove]
    static bool Reads(Client client, int n) => client.Read(n) == n + client.Offset;

    [ProveFails("calls Service::Read")]
    static bool NullClient(Client? client) => client!.Read(0) == client.Offset;

    [Prove]
    static bool Closed(int value) => Client.Echo(value) == value;

    [Prove]
    static bool ReadResult() => Client.Send(2).Result >= 2 && Client.Fetch().Result > 0;

    [ProveFails("skipped: [AssumeContract] await the task directly")]
    static bool Leaked() => Client.Send(1).IsCompleted;

    enum Stage { Waiting, Sent }
    enum Command { Send, Wait }
    static Stage Apply(Stage before, Command command) =>
        command == Command.Send && Client.Allow() ? Stage.Sent : before;

    [StateMachine(nameof(Apply), nameof(Stage.Waiting))]
    static bool AlwaysSent(Stage before, Command command, Stage after) => command != Command.Send || after == Stage.Sent;

    [Reachable(nameof(Apply), nameof(Stage.Waiting))]
    static bool CanSend(Stage state) => state == Stage.Sent;
}

sealed class Worker
{
    int stock;

    static int Record(int n)
    {
        Contract.Requires(n > 0);
        Contract.Ensures(Contract.Result<int>() > 0);
        return n;
    }

    static System.Threading.Tasks.Task<int> Outside() => throw new NotImplementedException();

    [Prove]
    public async System.Threading.Tasks.Task<bool> Checked()
    {
        int n = await Outside();
        return n <= 0 || Record(n) > 0;
    }

    [ProveFails("breaks the Requires of Worker::Record")]
    public async System.Threading.Tasks.Task Stale()
    {
        if (stock > 0)
        {
            await System.Threading.Tasks.Task.Yield();
            stock = Record(stock);
        }
    }

    [Prove]
    public async System.Threading.Tasks.Task<bool> TrustedResult()
    {
        int n = await Client.Send(1);
        return Record(n) > 0;
    }

    [ProveFails("returns false")]
    public async System.Threading.Tasks.Task<bool> SharedField()
    {
        if (stock < 0) return true;
        int sent = await Client.Send(stock);
        return sent >= stock;
    }

    [Prove]
    public async System.Threading.Tasks.Task<bool> Snapshot()
    {
        int saved = stock;
        return saved < 0 || await Client.Send(saved) >= saved;
    }

    [ProveFails("breaks the Requires of Service::Send")]
    public async System.Threading.Tasks.Task BadArgument()
    {
        await Client.Send(-1);
    }

    [Prove]
    public async System.Threading.Tasks.Task<bool> TrustedValue()
    {
        int n = await Client.Fetch();
        return Record(n) > 0;
    }
}

sealed class Loop
{
    int stock = 0;
    static System.Threading.Tasks.Task<bool> Send() => throw new NotImplementedException();

    static void Save(int n) => Contract.Requires(n > 0);

    [Prove]
    public async System.Threading.Tasks.Task Recheck()
    {
        while (stock > 0)
        {
            if (await Send() && stock > 0)
                Save(stock);
        }
    }

    [ProveFails("returns false")]
    public async System.Threading.Tasks.Task<bool> CarriedCounter()
    {
        int count = 0;
        while (stock > 0)
            if (await Send()) count++;
        return count == 0;
    }

    sealed record Batch(int Size);
    Batch batch = new(1);

    // The counter is any number when an iteration starts.
    [Prove]
    public async System.Threading.Tasks.Task CountsSends()
    {
        int count = 0;
        while (stock > 0)
        {
            if (await Send()) count++;
            if (count > 0) Save(count);
        }
    }

    [ProveFails("breaks the Requires of Loop::Save")]
    public async System.Threading.Tasks.Task SecondIteration()
    {
        int left = 1;
        while (stock > 0)
        {
            Save(left);
            left = 0;
            await Send();
        }
    }

    [Prove]
    public async System.Threading.Tasks.Task ReplacesBatch()
    {
        while (await Send())
        {
            if (batch.Size > 0) Save(batch.Size);
            batch = new Batch(0);
        }
    }

    // The next iteration can find the object this one made.
    [ProveFails("breaks the Requires of Loop::Save")]
    public async System.Threading.Tasks.Task MeetsItsOwnBatch()
    {
        batch = new Batch(1);
        while (await Send())
        {
            Save(batch.Size);
            batch = new Batch(0);
        }
    }

    [ProveFails("skipped: changing locals across async loop iterations")]
    public async System.Threading.Tasks.Task CarriesAnObject()
    {
        var next = new Batch(1);
        while (await Send())
        {
            Save(next.Size);
            next = new Batch(0);
        }
    }

    [ProveFails("breaks the Requires of Loop::Save")]
    public async System.Threading.Tasks.Task StaleLoop()
    {
        while (stock > 0)
        {
            if (await Send())
                Save(stock);
        }
    }
}

sealed class Depot(System.Net.Http.HttpClient client)
{
    int stock;
    readonly Queue<int> waiting = new();
    readonly Queue<string> names = new();
    readonly System.Net.Http.HttpClient client = client;

    public void Add(int n) { waiting.Enqueue(n); names.Enqueue(client.ToString()!); stock = n; }
    static Task<int> Outside() => throw new NotImplementedException();
    static void Save(int n) => Contract.Requires(n > 0);

    [Prove]
    public bool Unused() { if (stock > 0) Save(stock); return true; }

    [Prove]
    public async Task<string> Next()
    {
        int next = waiting.Dequeue();
        int sent = await Outside();
        if (sent > 0 && next > 0) Save(next);
        return "done";
    }

    [ProveFails("breaks the Requires of Depot::Save")]
    public async Task UncheckedNext()
    {
        int next = waiting.Dequeue();
        await Outside();
        Save(next);
    }

    [ProveFails("skipped: an element of a queue of String, which may be null")]
    public async Task NextName()
    {
        string name = names.Dequeue();
        await Outside();
        Save(name.Length + 1);
    }
}

// A queue's count stays the same until an await or a call that may change it.
sealed class Counted
{
    readonly Queue<int> waiting = new();
    readonly Queue<int> other = new();
    readonly Dictionary<string, string> states = new();
    Queue<int> current = new();
    int stock;

    static Task<int> Outside() => throw new NotImplementedException();
    static void Close(int left) => Contract.Requires(left == 0);
    [MethodImpl(MethodImplOptions.NoInlining)]
    void Refill() { waiting.Enqueue(1); stock = 1; }

    [Prove]
    public async Task CloseEmpty()
    {
        await Outside();
        stock = 2;
        if (waiting.Count == 0) Close(waiting.Count);
    }

    [Prove]
    public async Task CloseEmptyLoop()
    {
        while (waiting.Count == 0)
        {
            int woke = await Outside();
            if (woke == 0 && waiting.Count == 0) Close(waiting.Count);
        }
    }

    [ProveFails("breaks the Requires of Counted::Close")]
    public async Task StaleAfterAwait()
    {
        if (waiting.Count != 0) return;
        await Outside();
        Close(waiting.Count);
    }

    [ProveFails("breaks the Requires of Counted::Close")]
    public async Task StaleLoop()
    {
        while (waiting.Count == 0)
        {
            await Outside();
            Close(waiting.Count);
        }
    }

    [ProveFails("breaks the Requires of Counted::Close")]
    public async Task AfterEnqueue()
    {
        await Outside();
        if (waiting.Count != 0) return;
        waiting.Enqueue(1);
        Close(waiting.Count);
    }

    [ProveFails("breaks the Requires of Counted::OneLeft")]
    public async Task AfterDequeue()
    {
        await Outside();
        if (waiting.Count != 1) return;
        waiting.Dequeue();
        OneLeft(waiting.Count);
    }

    // Two fields may hold the same queue.
    [ProveFails("breaks the Requires of Counted::Close")]
    public async Task AfterAliasEnqueue()
    {
        await Outside();
        if (waiting.Count != 0) return;
        current.Enqueue(1);
        Close(waiting.Count);
    }

    [ProveFails("breaks the Requires of Counted::Close")]
    public async Task OtherQueue()
    {
        await Outside();
        if (waiting.Count == 0) Close(other.Count);
    }

    [ProveFails("breaks the Requires of Counted::Close")]
    public async Task AfterReplace()
    {
        await Outside();
        if (current.Count != 0) return;
        current = other;
        Close(current.Count);
    }

    [ProveFails("breaks the Requires of Counted::Close")]
    public async Task AfterHelper()
    {
        await Outside();
        if (waiting.Count != 0) return;
        Refill();
        Close(waiting.Count);
    }

    // The dictionary's comparer can add to the queue.
    [ProveFails("breaks the Requires of Counted::Close")]
    public async Task AfterDictionaryWrite()
    {
        await Outside();
        if (waiting.Count != 0) return;
        states["order"] = "sent";
        if (waiting != null) Close(waiting.Count);
    }

    static void OneLeft(int left) => Contract.Requires(left == 1);

    [Prove]
    public async Task ReplaceAndEnqueue()
    {
        await Outside();
        current = new Queue<int>();
        Close(current.Count);
        current.Enqueue(1);
    }

    [Prove]
    public async Task ReplaceInLoop()
    {
        while (await Outside() > 0)
        {
            current = new Queue<int>();
            current.Enqueue(1);
        }
    }
}

sealed class QueueOwner
{
    Queue<int> waiting = new();

    // A read must not assume away this method's own store.
    [ProveFails("stores null in QueueOwner::waiting|returns false")]
    public bool ReadAfterNull()
    {
        waiting = null!;
        return waiting != null;
    }
}

sealed class AsyncBox
{
    public int Value;
    static Task<AsyncBox> Echo(AsyncBox box) => Task.FromResult(box);

    [ProveFails("returns false")]
    public static async Task<bool> ReturnedAlias()
    {
        var box = new AsyncBox();
        var other = await Echo(box);
        if (other == null) return true;
        box.Value = 1;
        other.Value = 2;
        return box.Value == 1;
    }
}

sealed class StockIndex
{
    public Dictionary<string, string> States = new();
    public int Stock = 1;
    static void Save(int n) => Contract.Requires(n > 0);

    // Even a successful insertion can run a comparer that changes Stock.
    [ProveFails("breaks the Requires of StockIndex::Save")]
    public async Task StaleAfterInsert()
    {
        await Task.Yield();
        if (Stock > 0)
        {
            States["order"] = "sent";
            Save(Stock);
        }
    }

    [Prove]
    public async Task RecheckAfterInsert()
    {
        await Task.Yield();
        States["order"] = "sent";
        if (Stock > 0) Save(Stock);
    }
}

sealed class BatchLoop
{
    sealed class Item { }
    sealed class Batch
    {
        public Item Child = new();
        public Item? Optional = null;
    }

    Batch batch = new();
    static Task Pause() => Task.CompletedTask;

    [Prove]
    public async Task<bool> RequiredChild(int limit)
    {
        int sent = 0;
        while (sent < limit)
        {
            batch = new Batch();
            sent++;
            await Pause();
        }
        return batch.Child != null;
    }

    [ProveFails("returns false")]
    public async Task<bool> OptionalChild(int limit)
    {
        int sent = 0;
        while (sent < limit)
        {
            batch = new Batch();
            sent++;
            await Pause();
        }
        return limit <= 0 || batch.Optional != null;
    }
}

namespace Shop.Orders
{
    static class Client
    {
        public static Task<bool> Send(int n) => throw new NotImplementedException();
        public static Task<bool> Send(string order) => throw new NotImplementedException();
        public static Task<bool> Confirm(int n) => throw new NotImplementedException();
    }

    static class Specs
    {
        // The global Client.Send returns Task<int>. Only the namespaced
        // overload matches the witness, and a hint must never bind it.
        [AssumeContract("Client::Send"), ProveFails("skipped: Did you mean Shop.Orders.Client::Send?")]
        static bool SendContract(int n)
        {
            Contract.Requires(n > 0);
            return true;
        }

        [Prove]
        public static async Task Caller(int n) { await Client.Send(n); }

        [Prove]
        public static async Task OtherSendOverload() { await Client.Send("order"); }

        [AssumeContract("Shop.Orders.Client::Confirm")]
        static bool ConfirmContract(int n)
        {
            Contract.Requires(n > 0);
            return true;
        }

        [ProveFails("breaks the Requires of Shop.Orders.Specs::ConfirmContract")]
        public static async Task CheckedCaller(int n) { await Client.Confirm(n); }
    }
}

namespace North
{
    static class Price
    {
        public static int Quote(int n) => n;
    }
}

namespace South
{
    static class Price
    {
        public static int Quote(int n) => n;
    }
}

static class Quotes
{
    [AssumeContract("Price::Quote"), ProveFails("skipped: choose from North.Price::Quote, South.Price::Quote")]
    static int QuoteContract(int n)
    {
        Contract.Requires(n > 0);
        return n;
    }

    [Prove]
    static bool QuoteCaller(int n) => North.Price.Quote(n) == n;
}

static class UnmatchedCalls
{
    [ProveFails("fails a Contract.Assert")]
    static async Task FailedCaller(int n)
    {
        await Shop.Orders.Client.Send(n);
        Contract.Assert(n > 0);
    }

    [AssumeContract("Task::FromResult<Boolean>"), ProveFails("skipped: Did you mean System.Threading.Tasks.Task::FromResult<Boolean>?")]
    static bool CompletedContract(bool value)
    {
        Contract.Requires(value);
        return true;
    }

    [Prove]
    static async Task<bool> AwaitCompleted() => await Task.FromResult(true);
}

static class Scenarios
{
    static int Draw(int count) => Scoring.Pick(count);

    [AssumeContract("Scoring::Pick", nameof(FirstDraw))]
    static int First(int count)
    {
        Contract.Requires(count > 0);
        Contract.Ensures(Contract.Result<int>() == 0);
        return 0;
    }

    [AssumeContract("Scoring::Pick", "Scenarios::LastDraw(Int32)Boolean")]
    static int Last(int count)
    {
        Contract.Requires(count > 0);
        Contract.Ensures(Contract.Result<int>() == count - 1);
        return count - 1;
    }

    static int CheckedDraw(int n)
    {
        Contract.Requires(n > 0);
        Contract.Ensures(Contract.Result<int>() < n);
        return Draw(n);
    }

    [Prove] static bool FirstDraw(int n) => n <= 1 || Draw(n) == 0;
    [Prove] static bool LastDraw(int n) => n <= 1 || CheckedDraw(n) == n - 1;
    [ProveFails("returns false")] static bool DefaultDraw() => Draw(2) == 0;

    [AssumeContract("Scoring::Pick", "Typo"), ProveFails("skipped: [AssumeContract] cannot resolve a unique spec")]
    static int NoSuchSpec(int n) => 0;

    [AssumeContract("Scoring::Pick", nameof(Draw)), ProveFails("skipped: [AssumeContract] Scenarios::Draw must be a [Prove]")]
    static int NotASpec(int n) => 0;

    [AssumeContract("Scoring::Pick", nameof(Conflict)), ProveFails("skipped: [AssumeContract] found more than one contract")]
    static int Duplicate(int n) => 0;

    [AssumeContract("Scoring::Pick", "Scenarios::Conflict"), ProveFails("skipped: [AssumeContract] found more than one contract")]
    static int AlsoDuplicate(int n) => 0;

    [ProveFails("skipped: [AssumeContract] found more than one contract")] static bool Conflict() => Draw(2) == 0;

    [AssumeContract("Scoring::Pick", nameof(NoRead))]
    static int UnusedPick(int n)
    {
        Contract.Ensures(Contract.Result<int>() == 0);
        return 0;
    }

    [ProveFails("skipped: [AssumeContract] did not use Scenarios::UnusedPick")]
    static bool NoRead() => true;
}

static class Speech
{
    static Task<int> Read(int index) => throw new NotImplementedException();

    [AssumeContract("Speech::Read", nameof(Interrupted))]
    static int Disconnect(int index)
    {
        Contract.Requires(index >= 0 && index <= 1);
        Contract.Ensures(index == 0
            ? Contract.Result<int>() >= 1 && Contract.Result<int>() <= 4096
            : Contract.Result<int>() == -1);
        return index == 0 ? 1 : -1;
    }

    [Prove]
    static async Task<bool> Interrupted()
    {
        int first = await Read(0);
        if (first <= 0) return false;
        int second = await Read(1);
        return second == -1;
    }
}

static class ScopeIsolation
{
    static int Pick() => 0;
    static int A(int n) => 0;

    [AssumeContract("ScopeIsolation::Pick", nameof(Scoped))]
    static int One()
    {
        Contract.Ensures(Contract.Result<int>() == 1);
        return 1;
    }

    [Prove]
    static bool Scoped()
    {
        Contract.Ensures(Contract.Result<bool>());
        return Pick() == 1;
    }

    [ProveFails("skipped: [AssumeContract] cannot reuse the scoped summary")]
    static bool Unrelated() => Pick() == 0 && Scoped();

    [AssumeContract("ScopeIsolation::A", nameof(MixedClauses))]
    static int ZeroWhenAllowed(int n)
    {
        Contract.Ensures(Contract.Result<int>() == 0 && (n != 0 || Pick() == 0));
        return 0;
    }

    [AssumeContract("ScopeIsolation::Pick", nameof(MixedClauses))]
    static int Different()
    {
        Contract.Ensures(Contract.Result<int>() == 1);
        return 1;
    }

    [ProveFails("skipped: [AssumeContract] scoped call inside another contract")]
    static bool MixedClauses(int n) => A(n) == 0 && n != 0;

    static bool Every()
    {
        Contract.Ensures(Contract.Result<bool>());
        return new[] { 0 }.All(x => Pick() == x);
    }

    [AssumeContract("ScopeIsolation::Pick", nameof(ThroughLambda))]
    static int Nonzero()
    {
        Contract.Ensures(Contract.Result<int>() == 1);
        return 1;
    }

    [ProveFails("skipped: [AssumeContract] cannot follow a scoped call through ScopeIsolation::Every")]
    static bool ThroughLambda() => Pick() == 1 && Every();

    [AssumeContract("ScopeIsolation::Pick", nameof(NeverCalled))]
    static int UnreachablePick()
    {
        Contract.Ensures(Contract.Result<int>() == 0);
        return 0;
    }

    [ProveFails("skipped: [AssumeContract] did not use ScopeIsolation::UnreachablePick")]
    static bool NeverCalled(int n)
    {
        Contract.Requires(n > 10);
        return n > 5 || Pick() == 0;
    }
}

static class Prices
{
    static int Read(int id) => throw new NotImplementedException();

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

    [ProveFails("breaks the Requires of Prices::Invoice")]
    static bool InvalidId() => Invoice(0) > 0;

    [ProveFails("breaks its Ensures")]
    static int Overpromised(int id)
    {
        Contract.Requires(id > 0);
        Contract.Ensures(Contract.Result<int>() == 1);
        Prove.UseContract(nameof(StoredPrice));
        return Read(id) + 1;
    }

    [ProveFails("skipped: Prove.UseContract needs a unique [ContractModel]")]
    static int MissingModel(int id)
    {
        Contract.Ensures(Contract.Result<int>() > 0);
        Prove.UseContract("Missing");
        return 1;
    }

    [ContractModel("Client::Send")]
    static int Unavailable(int id)
    {
        Contract.Ensures(Contract.Result<int>() == 503);
        return 503;
    }

    static bool ShouldRetry(int id)
    {
        Contract.Requires(id > 0);
        Contract.Ensures(Contract.Result<bool>());
        Prove.UseContract(nameof(Unavailable));
        return Client.Send(id).Result == 503;
    }

    [ContractModel("Prices::Read"), ProveFails("breaks its Ensures")]
    static int ImpossiblePrice(int id)
    {
        Contract.Ensures(Contract.Result<int>() == 0);
        return 1;
    }

    [ProveFails("relies on the contract of Prices::ImpossiblePrice, which is not proved")]
    static int BrokenInvoice(int id)
    {
        Contract.Ensures(Contract.Result<int>() == 0);
        Prove.UseContract(nameof(ImpossiblePrice));
        return Read(id);
    }

    [ProveFails("relies on the contract of Prices::BrokenInvoice, which is not proved")]
    static bool BrokenReceipt(int id) => BrokenInvoice(id) == 0;
}

static class Ledger
{
    static void Save(int id, int price) => throw new NotImplementedException();
    static int Read(int id) => throw new NotImplementedException();

    [StatefulModel("Ledger::Save")]
    static void StorePrice(int id, int price) => Prove.ModelWrite("prices", id, price);

    [StatefulModel("Ledger::Read")]
    static int ReadPrice(int id) => Prove.ModelRead("prices", id);

    static int RoundTrip(int id, int price)
    {
        Contract.Ensures(Contract.Result<int>() == price);
        Prove.UseContract(nameof(StorePrice));
        Prove.UseContract(nameof(ReadPrice));
        Save(id, price);
        int result = Read(id);
        Prove.CalledExactlyOnce("Ledger::Save");
        Prove.CalledBefore("Ledger::Save", "Ledger::Read");
        return result;
    }

    [Prove] static bool ReceiptMatches(int id, int price) => RoundTrip(id, price) == price;

    [StatefulModel("Ledger::Save", nameof(SeparateKeys))]
    static void Store(int id, int price) => Prove.ModelWrite("prices", id, price);

    [StatefulModel("Ledger::Read", nameof(SeparateKeys))]
    static int Load(int id) => Prove.ModelRead("prices", id);

    static void WriteIf(bool enabled, int id, int price)
    {
        if (enabled) Save(id, price);
    }

    [Prove]
    static bool SeparateKeys(int id, int other, int price, bool enabled)
    {
        Save(id, price);
        WriteIf(enabled, other, 42);
        int result = Read(id);
        if (enabled) Prove.CalledExactly("Ledger::Save", 2);
        else Prove.CalledExactlyOnce("Ledger::Save");
        Prove.CalledBefore("Ledger::Save", "Ledger::Read");
        return result == (enabled && id == other ? 42 : price)
            && Read(other) == (enabled ? 42 : id == other ? price : 0);
    }

    static void Pay() { }
    static void Ship() { }
    static void Refund() { }
    static void Charge() { Contract.Ensures(true); Pay(); }

    [Prove]
    static bool Checkout()
    {
        Charge();
        Ship();
        Prove.CalledExactlyOnce("Ledger::Pay");
        Prove.CalledBefore("Ledger::Pay", "Ledger::Ship");
        Prove.NeverCalled("Ledger::Refund");
        return true;
    }

    [ProveFails("breaks Prove.CalledExactlyOnce")]
    static bool DuplicateCharge(bool repeat)
    {
        Pay();
        if (repeat) Pay();
        Prove.CalledExactlyOnce("Ledger::Pay");
        return true;
    }

    [ProveFails("breaks Prove.CalledBefore")]
    static bool ShippedEarly()
    {
        Ship();
        Pay();
        Prove.CalledBefore("Ledger::Pay", "Ledger::Ship");
        return true;
    }

    [ProveFails("breaks Prove.NeverCalled")]
    static bool UnexpectedRefund(bool cancel)
    {
        if (cancel) Refund();
        Prove.NeverCalled("Ledger::Refund");
        return true;
    }

    [ProveFails("skipped: call checks need a unique static target")]
    static bool Typo()
    {
        Prove.NeverCalled("Ledger::TypoInName");
        return true;
    }

    [ProveFails("breaks Prove.CalledBefore")]
    static bool MissingShipment()
    {
        Pay();
        Prove.CalledBefore("Ledger::Pay", "Ledger::Ship");
        return true;
    }

    [ProveFails("breaks Prove.CalledBefore")]
    static bool RepeatedAfterShipment()
    {
        Pay();
        Ship();
        Pay();
        Prove.CalledBefore("Ledger::Pay", "Ledger::Ship");
        return true;
    }

    [OpaqueDeterministic]
    static int HiddenPayment(int n) { Pay(); return n; }

    [ProveFails("skipped: cannot track calls through an opaque helper")]
    static bool HiddenCall()
    {
        HiddenPayment(1);
        Prove.NeverCalled("Ledger::Pay");
        return true;
    }

    [ProveFails("skipped: cannot track calls through a callback")]
    static bool IndirectCall()
    {
        Action pay = new Action(Pay);
        pay();
        Prove.NeverCalled("Ledger::Pay");
        return true;
    }

    [ProveFails("skipped: no feasible path to the call check")]
    static bool UnreachableCheck(int n)
    {
        Contract.Requires(n > 0);
        if (n < 0) Prove.NeverCalled("Ledger::Pay");
        return true;
    }

    [StatefulModel("Ledger::Read", nameof(InvalidRead))]
    static int PositiveOnly(int id)
    {
        Contract.Requires(id > 0);
        return Prove.ModelRead("prices", id);
    }

    [ProveFails("breaks the Requires of Ledger::PositiveOnly")]
    static bool InvalidRead() => Read(0) == 0;

    [StatefulModel("Ledger::Read"), OpaqueDeterministic, ProveFails("skipped: [StatefulModel] cannot promise determinism")]
    static int Conflicting(int id) => Prove.ModelRead("prices", id);

    [StatefulModel("Ledger::Read"), ProveFails("skipped: [StatefulModel] only ModelRead")]
    static int HiddenAssumption(int id)
    {
        Prove.Assume(id > 0);
        return id;
    }

    [ProveFails("skipped: ModelRead and ModelWrite require")]
    static bool OutsideModel() => Prove.ModelRead("prices", 0) == 0;

    [StatefulModel("Ledger::Read", nameof(Empty))]
    static int EmptyRead(int id) => Prove.ModelRead("prices", id);

    [Prove] static bool Empty(int id) => Read(id) == 0;
}

static class Audio
{
    static Task<int> Read(int channel) => throw new NotImplementedException();

    [StatefulModel("Audio::Read", nameof(Disconnects))]
    static int NextChunk(int channel)
    {
        int index = Prove.ModelRead("cursor", channel);
        Prove.ModelWrite("cursor", channel, index + 1);
        return index == 0 ? 4096 : -1;
    }

    [Prove]
    static async Task<bool> Disconnects(int channel)
    {
        int first = await Read(channel);
        int second = await Read(channel);
        Prove.CalledExactly("Audio::Read", 2);
        Prove.CalledInSequence("Audio::Read", "Audio::Read");
        Prove.CalledInSequence(Prove.Call("Audio::Read", channel), Prove.Call("Audio::Read", channel));
        Prove.AlwaysCalledWith("Audio::Read", channel);
        return first == 4096 && second == -1;
    }

    static void Connect(int sessionId) { }
    static void Send(int sessionId, int chunk) { }
    static void Finish(int sessionId) { }

    static void SendChunks(int id, int first, int second)
    {
        Contract.Ensures(true);
        Send(id, first);
        Send(id, second);
    }

    [Prove]
    static bool StreamChunks(int sessionId)
    {
        Connect(sessionId);
        SendChunks(sessionId, 0, 1);
        Finish(sessionId);
        Prove.CalledInSequence(
            Prove.Call("Audio::Connect", sessionId),
            Prove.Call("Audio::Send", sessionId, 0),
            Prove.Call("Audio::Send", sessionId, 1),
            Prove.Call("Audio::Finish", sessionId));
        // A name alone matches any arguments and still consumes an occurrence.
        Prove.CalledInSequence("Audio::Send", Prove.Call("Audio::Send(Int32,Int32)Void", sessionId, 1));
        return true;
    }

    [ProveFails("breaks Prove.CalledInSequence at position 1|breaks Prove.CalledInSequence at position 2")]
    static bool SwappedChunks()
    {
        SendChunks(7, 1, 0);
        Prove.CalledWith("Audio::Send", 7, 0);
        Prove.CalledWith("Audio::Send", 7, 1);
        Prove.CalledInSequence(Prove.Call("Audio::Send", 7, 0), Prove.Call("Audio::Send", 7, 1));
        return true;
    }

    [ProveFails("breaks Prove.CalledInSequence at position 2")]
    static bool DuplicateChunk(bool duplicate)
    {
        Send(7, 0);
        if (duplicate) Send(7, 0);
        else Send(7, 1);
        Prove.CalledInSequence(Prove.Call("Audio::Send", 7, 0), Prove.Call("Audio::Send", 7, 1));
        return true;
    }

    [Prove]
    static bool ConditionalChunks(bool retry, int id)
    {
        if (retry) Send(id, 0);
        else Send(id, 1);
        Send(id, 2);
        Prove.CalledInSequence(Prove.Call("Audio::Send", id, retry ? 0 : 1), Prove.Call("Audio::Send", id, 2));
        return true;
    }

    [Prove]
    static bool InterruptedSequence(int x)
    {
        Contract.Requires(x == 0 || x == 1);
        Send(7, x);
        Send(7, x);
        try
        {
            Prove.CalledInSequence(Prove.Call("Audio::Send", 7, 1), Prove.Call("Audio::Send", 7, 1 / x));
        }
        catch (DivideByZeroException) { return x == 0; }
        return x == 1;
    }

    [ProveFails("breaks Prove.CalledInSequence at position 1")]
    static bool CompletedMismatch(int x)
    {
        Contract.Requires(x == 0 || x == 1);
        Send(7, 0);
        Send(7, x);
        try
        {
            Prove.CalledInSequence(Prove.Call("Audio::Send", 7, 1), Prove.Call("Audio::Send", 7, 1 / x));
        }
        catch (DivideByZeroException) { return x == 0; }
        return x == 1;
    }

    [ProveFails("skipped: argument checks need the exact parameter count and types")]
    static bool WrongStepType()
    {
        Send(7, 0);
        Prove.CalledInSequence(Prove.Call("Audio::Send", 7, false));
        return true;
    }

    [ProveFails("skipped: put Prove.Call directly inside Prove.CalledInSequence")]
    static bool DetachedStep()
    {
        Prove.Call("Audio::Send", 7, 0);
        return true;
    }

    [ProveFails("skipped: Prove.CalledInSequence needs one initializer on every path")]
    static bool BypassStep(bool bypass)
    {
        Send(7, 0);
        Prove.CalledInSequence(bypass ? new[] { Prove.Call("Audio::Send", 7, 0) } : new[] { "Audio::Send" });
        return true;
    }
}

static class EffectChecks
{
    static void Pay() { }
    static int Read(int channel) => throw new NotImplementedException();

    static async Task<int> PayLater()
    {
        await Task.Yield();
        Pay();
        return 0;
    }

    [ProveFails("skipped: use a scoped model for an observed outside task")]
    static async Task<bool> AsyncPayment()
    {
        await PayLater();
        Prove.NeverCalled("EffectChecks::Pay");
        return true;
    }

    static async Task<int> WaitOnly()
    {
        await Task.Yield();
        return 0;
    }

    [Prove]
    static async Task<bool> UnobservedAwait()
    {
        await WaitOnly();
        Prove.NeverCalled("EffectChecks::Pay");
        return true;
    }

    static async Task<int> Advance(int channel)
    {
        await Task.Yield();
        return Read(channel);
    }

    [StatefulModel("EffectChecks::Read", nameof(AsyncCursor))]
    static int AsyncStep(int channel)
    {
        int old = Prove.ModelRead("cursor", channel);
        Prove.ModelWrite("cursor", channel, old + 1);
        return old;
    }

    [ProveFails("skipped: use a scoped model for an observed outside task")]
    static async Task<bool> AsyncCursor(int channel)
    {
        await Advance(channel);
        return Read(channel) == 0;
    }

    interface IPayment { int Send(); }
    class PaymentBase { public virtual int Send() => 1; }
    sealed class Payment : PaymentBase, IPayment
    {
        public override int Send() { Pay(); return 1; }
    }

    static int Dispatch()
    {
        Contract.Ensures(Contract.Result<int>() == 1);
        IPayment payment = new Payment();
        return payment.Send();
    }

    [ProveFails("skipped: [AssumeContract] cannot follow a scoped call through EffectChecks::Dispatch")]
    static bool VirtualPayment()
    {
        Dispatch();
        Prove.NeverCalled("EffectChecks::Pay");
        return true;
    }

    [ProveFails("breaks Prove.NeverCalled")]
    static bool DirectPayment()
    {
        IPayment payment = new Payment();
        payment.Send();
        Prove.NeverCalled("EffectChecks::Pay");
        return true;
    }

    static int DispatchOverride()
    {
        Contract.Ensures(Contract.Result<int>() == 1);
        PaymentBase payment = new Payment();
        return payment.Send();
    }

    [ProveFails("breaks Prove.NeverCalled")]
    static bool OverriddenPayment()
    {
        DispatchOverride();
        Prove.NeverCalled("EffectChecks::Pay");
        return true;
    }

    [StatefulModel("EffectChecks::Read")]
    static int NextIndex(int channel)
    {
        int old = Prove.ModelRead("cursor", channel);
        Prove.ModelWrite("cursor", channel, old + 1);
        return old;
    }

    [Deterministic, ProveFails("skipped: [Deterministic] cannot compare stateful models")]
    static int RepeatableCursor(int channel)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        Prove.UseContract(nameof(NextIndex));
        return Read(channel);
    }

    [ProveFails("breaks its Ensures")]
    static int CursorDelta(int channel)
    {
        Contract.Ensures(Contract.Result<int>() == 0);
        Prove.UseContract(nameof(NextIndex));
        int first = Read(channel);
        return Read(channel) - first;
    }

    static bool PayAndReturn() { Pay(); return true; }
    static bool CheckPayment() => PayAndReturn();

    [ProveFails("skipped: stateful models and call checks need a sequential method body")]
    static bool PaymentInClause()
    {
        Contract.Requires(CheckPayment());
        Prove.CalledExactlyOnce("EffectChecks::Pay");
        return true;
    }

    [ProveFails("skipped: stateful models and call checks need a sequential method body")]
    static bool PaymentInPostcondition()
    {
        Contract.Ensures(CheckPayment());
        Prove.NeverCalled("EffectChecks::Pay");
        return true;
    }

    [Prove]
    static bool PaymentInBody(int amount)
    {
        Contract.Requires(amount > 0);
        CheckPayment();
        Prove.CalledExactlyOnce("EffectChecks::Pay");
        return true;
    }

    static bool StartsAtZero(int channel) => Read(channel) == 0;

    [StatefulModel("EffectChecks::Read", nameof(CursorInClause))]
    static int ClauseStep(int channel)
    {
        int old = Prove.ModelRead("cursor", channel);
        Prove.ModelWrite("cursor", channel, old + 1);
        return old;
    }

    [ProveFails("skipped: stateful models and call checks need a sequential method body")]
    static bool CursorInClause(int channel)
    {
        Contract.Requires(StartsAtZero(channel));
        return Read(channel) == 1;
    }

    [StatefulModel("EffectChecks::Read"), ProveFails("skipped: [StatefulModel] cannot also carry [ProveFails]")]
    static int NegativeModel(int channel) => Prove.ModelRead("cursor", channel);

    [StatefulModel("EffectChecks::Read"), StateMachine("Apply", "Initial"),
     ProveFails("skipped: [StatefulModel] cannot also carry [StateMachine]")]
    static int MachineModel(int channel) => Prove.ModelRead("cursor", channel);

    [StatefulModel("EffectChecks::Read"), Reachable("Apply", "Initial"),
     ProveFails("skipped: [StatefulModel] cannot also carry [Reachable]")]
    static int ReachabilityModel(int channel) => Prove.ModelRead("cursor", channel);

    [ProveFails("skipped: [StatefulModel] cannot also carry [ProveFails]")]
    static int InvalidModelCaller(int channel)
    {
        Contract.Ensures(Contract.Result<int>() == 0);
        Prove.UseContract(nameof(NegativeModel));
        return Read(channel);
    }
}

static class Session
{
    static void Connect() { }
    static void Send() { }
    static void Finish() { }
    static void Log() { }

    static void SendPair()
    {
        Contract.Ensures(true);
        Send();
        Log();
        Send();
    }

    [Prove]
    static bool SendStream()
    {
        Connect();
        SendPair();
        Prove.CalledInSequence("Session::Connect", "Session::Send", "Session::Send");
        Finish();
        Prove.CalledInSequence("Session::Connect", "Session::Send", "Session::Send()Void", "Session::Finish");
        Prove.CalledInSequence("Session::Send", "Session::Log", "Session::Send");
        Prove.CalledExactlyOnce("Session::Log");
        return true;
    }

    [ProveFails("breaks Prove.CalledInSequence")]
    static bool WrongOrder(bool early)
    {
        Connect();
        Send();
        if (early) Finish();
        Send();
        if (!early) Finish();
        Prove.CalledInSequence("Session::Connect", "Session::Send", "Session::Send", "Session::Finish");
        return true;
    }

    [ProveFails("breaks Prove.CalledInSequence")]
    static bool ExtraSend(bool retry)
    {
        Send();
        if (retry) Send();
        Prove.CalledInSequence("Session::Send");
        return true;
    }

    [ProveFails("breaks Prove.CalledInSequence")]
    static bool MissingFinish()
    {
        Connect();
        Prove.CalledInSequence("Session::Connect", "Session::Finish");
        return true;
    }

    [ProveFails("breaks Prove.CalledInSequence")]
    static bool UnexpectedPrefix()
    {
        Finish();
        Connect();
        Finish();
        Prove.CalledInSequence("Session::Connect", "Session::Finish");
        return true;
    }

    [ProveFails("skipped: Prove.CalledInSequence needs a nonempty list")]
    static bool EmptySequence()
    {
        Prove.CalledInSequence();
        return true;
    }

    [ProveFails("skipped: call checks need a unique static target")]
    static bool UnknownSequenceTarget()
    {
        Prove.CalledInSequence("Session::Typo");
        return true;
    }

    [ProveFails("skipped: no feasible path to the call check")]
    static bool UnreachableSequence(int n)
    {
        Contract.Requires(n > 0);
        if (n < 0) Prove.CalledInSequence("Session::Connect");
        return true;
    }

    [ProveFails("skipped: different string lists or arrays meet")]
    static bool DifferentSequences(bool swap)
    {
        Connect();
        Prove.CalledInSequence(swap ? new[] { "Session::Send" } : new[] { "Session::Connect" });
        return true;
    }

    [Prove]
    static bool OptionalSend(bool ready)
    {
        Connect();
        if (ready) Send();
        Finish();
        if (ready) Prove.CalledInSequence("Session::Connect", "Session::Send", "Session::Finish");
        else Prove.CalledInSequence("Session::Connect", "Session::Finish");
        return true;
    }

    [ProveFails("breaks Prove.CalledInSequence")]
    static async Task<bool> FinishedBeforeSend()
    {
        Finish();
        await Task.Yield();
        Send();
        Prove.CalledInSequence("Session::Send", "Session::Finish");
        return true;
    }

    [ProveFails("skipped: Prove.CalledInSequence needs literal Type::Method names")]
    static bool DynamicTarget(string name)
    {
        Prove.CalledInSequence(name);
        return true;
    }
}

static class Bank
{
    static void Charge(int customer, int amount) { }
    static void Audit(int customer, bool accepted, int amount, bool retry) { }

    static void Checkout(int customer, int amount)
    {
        Contract.Ensures(true);
        Charge(customer, amount);
    }

    [Prove]
    static bool CorrectPayment(int customer, int amount, int tax)
    {
        Checkout(customer, amount + tax);
        Prove.CalledExactlyOnce("Bank::Charge");
        Prove.CalledWith("Bank::Charge", customer, tax + amount);
        Prove.AlwaysCalledWith("Bank::Charge", customer, amount + tax);
        Prove.NeverCalledWith("Bank::Charge", customer, amount + tax + 1);
        return true;
    }

    [Prove]
    static bool MatchingRetries(int id, int amount, bool retry)
    {
        Charge(id, amount);
        if (retry) Charge(id, amount);
        Prove.AlwaysCalledWith("Bank::Charge", id, amount);
        return true;
    }

    [Prove]
    static bool SeparateTuples(int id, int amount)
    {
        Charge(id, amount + 1);
        Prove.NeverCalledWith("Bank::Charge", id + 1, amount);
        Charge(id + 1, amount);
        Prove.CalledWith("Bank::Charge", id, amount + 1);
        Prove.CalledWith("Bank::Charge(Int32,Int32)Void", id + 1, amount);
        Prove.NeverCalledWith("Bank::Charge", id, amount);
        return true;
    }

    [ProveFails("breaks Prove.CalledWith")]
    static bool CannotMixCalls(int id, int amount)
    {
        Charge(id, amount + 1);
        Charge(id + 1, amount);
        Prove.CalledWith("Bank::Charge", id, amount);
        return true;
    }

    [ProveFails("breaks Prove.AlwaysCalledWith")]
    static bool WrongRetry(bool retry)
    {
        Charge(1, 10);
        if (retry) Charge(1, 11);
        Prove.AlwaysCalledWith("Bank::Charge", 1, 10);
        return true;
    }

    [ProveFails("breaks Prove.NeverCalledWith")]
    static bool ForbiddenCharge(bool blocked)
    {
        if (blocked) Charge(1, 10);
        Prove.NeverCalledWith("Bank::Charge", 1, 10);
        return true;
    }

    [ProveFails("breaks Prove.CalledWith")]
    static bool MissingCharge(bool enabled)
    {
        if (enabled) Charge(1, 10);
        Prove.CalledWith("Bank::Charge", 1, 10);
        return true;
    }

    [ProveFails("breaks Prove.AlwaysCalledWith")]
    static bool AlwaysNeedsCall()
    {
        Prove.AlwaysCalledWith("Bank::Charge", 1, 10);
        return true;
    }

    [Prove]
    static bool BeforeCharge()
    {
        Prove.NeverCalledWith("Bank::Charge", 1, 10);
        Charge(1, 10);
        Prove.CalledWith("Bank::Charge", 1, 10);
        return true;
    }

    [Prove]
    static bool AuditSnapshot(int id, int amount, bool retry)
    {
        Audit(id, amount > 0, amount, retry);
        amount++;
        Prove.CalledWith("Bank::Audit", id, amount - 1 > 0, amount - 1, retry);
        Prove.NeverCalledWith("Bank::Audit", id, amount - 1 > 0, amount - 1, !retry);
        return true;
    }

    [Prove]
    static bool ChosenAmount(int id, int amount, bool waived)
    {
        if (waived) Charge(id, 0);
        else Charge(id, amount);
        Prove.AlwaysCalledWith("Bank::Charge", id, waived ? 0 : amount);
        return true;
    }

    [ProveFails("skipped: argument checks need the exact parameter count and types")]
    static bool WrongArity()
    {
        Prove.NeverCalledWith("Bank::Charge", 0);
        return true;
    }

    [ProveFails("skipped: argument checks need the exact parameter count and types")]
    static bool WrongType()
    {
        Prove.NeverCalledWith("Bank::Charge", 1, false);
        return true;
    }

    [ProveFails("skipped: argument checks need one to four int or bool values")]
    static bool UnsupportedText()
    {
        Prove.NeverCalledWith("Bank::Charge", 1, "10");
        return true;
    }

    [ProveFails("skipped: argument checks need a literal")]
    static bool DynamicName(string target)
    {
        Prove.NeverCalledWith(target, 1, 10);
        return true;
    }

    [ProveFails("skipped: no feasible path to the call check")]
    static bool UnreachableArguments(int amount)
    {
        Contract.Requires(amount > 0);
        if (amount < 0) Prove.NeverCalledWith("Bank::Charge", 1, amount);
        return true;
    }

    [ProveFails("breaks Prove.NeverCalledWith")]
    static async Task<bool> ChargeAcrossAwait(int amount)
    {
        Checkout(10, amount);
        await Task.Yield();
        Prove.NeverCalledWith("Bank::Charge", 10, amount);
        return true;
    }

    [ProveFails("breaks Prove.CalledWith")]
    static bool SwappedPayment(int customer, int amount)
    {
        Checkout(amount, customer);
        Prove.CalledExactlyOnce("Bank::Charge");
        Prove.CalledWith("Bank::Charge", customer, amount);
        return true;
    }
}

static class ObservedContract
{
    static int Charge(int n) => throw new NotImplementedException();

    [AssumeContract("ObservedContract::Charge")]
    static int ChargeModel(int n)
    {
        Contract.Ensures(Contract.Result<int>() == n);
        return n;
    }

    [ProveFails("breaks Prove.CalledWith")]
    static bool WitnessOnly()
    {
        ChargeModel(123);
        Prove.CalledWith("ObservedContract::Charge", 123);
        return true;
    }

    [ProveFails("breaks Prove.CalledInSequence")]
    static bool WitnessSequence()
    {
        ChargeModel(123);
        Prove.CalledInSequence(Prove.Call("ObservedContract::Charge", 123));
        return true;
    }

    static int ChargeThroughHelper(int amount)
    {
        Contract.Ensures(Contract.Result<int>() == amount);
        return Charge(amount);
    }

    [Prove]
    static bool OnlyTargetCounts()
    {
        ChargeThroughHelper(123);
        ChargeModel(999);
        Prove.CalledExactlyOnce("ObservedContract::Charge");
        Prove.AlwaysCalledWith("ObservedContract::Charge", 123);
        Prove.CalledInSequence("ObservedContract::Charge");
        Prove.CalledInSequence(Prove.Call("ObservedContract::Charge", 123));
        return true;
    }
}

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

    [StatefulModel("Streaming::Send", nameof(CancelOrSend))]
    static int MayCancel(int session, int chunk)
    {
        if (chunk < 0) throw new TaskCanceledException();
        return chunk;
    }

    [Prove]
    static async Task<bool> CancelOrSend(int session, int chunk)
    {
        try
        {
            int sent = await Send(session, chunk);
            Finish(session);
            return chunk >= 0 && sent == chunk;
        }
        catch (OperationCanceledException)
        {
            Prove.CalledExactlyOnce("Streaming::Send");
            Prove.NeverCalled("Streaming::Finish");
            return chunk < 0;
        }
    }

    [StatefulModel("Streaming::Send", nameof(WrongRetry))]
    static int RetryOnce(int session, int chunk)
    {
        int attempt = Prove.ModelRead("attempt", session);
        Prove.ModelWrite("attempt", session, attempt + 1);
        if (attempt == 0) throw new TimeoutException();
        return chunk;
    }

    [ProveFails("breaks Prove.CalledInSequence at position 2")]
    static async Task<bool> WrongRetry(int session)
    {
        try { await Send(session, 0); }
        catch (TimeoutException) { await Send(session, 1); }
        Prove.CalledInSequence(Prove.Call("Streaming::Send", session, 0), Prove.Call("Streaming::Send", session, 0));
        return true;
    }

    [StatefulModel("Streaming::Send", nameof(MissedCancellation))]
    static int CancelSend(int session, int chunk) => throw new OperationCanceledException();

    [ProveFails("await throws System.OperationCanceledException")]
    static async Task<bool> MissedCancellation()
    {
        try { await Send(1, 0); }
        catch (TaskCanceledException) { return true; }
        return true;
    }

    static ValueTask<int> Read(int channel) => throw new NotImplementedException();

    [StatefulModel("Streaming::Read", nameof(UncaughtTimeout))]
    static int ReadTimeout(int channel)
    {
        if (channel == 7) throw new TimeoutException();
        return 1;
    }

    [ProveFails("await throws System.TimeoutException")]
    static async Task<bool> UncaughtTimeout(int channel) => await Read(channel) == 1;

    static int Sync(int n) => n;

    [StatefulModel("Streaming::Sync"), ProveFails("skipped: [StatefulModel] modeled failures require a task target")]
    static int SyncFailure(int n) => throw new TimeoutException();

    [StatefulModel("Streaming::Send", nameof(InvalidAttempt))]
    static int GuardedSend(int session, int chunk)
    {
        Contract.Requires(chunk >= 0);
        throw new TimeoutException();
    }

    [ProveFails("breaks the Requires of Streaming::GuardedSend")]
    static async Task<bool> InvalidAttempt()
    {
        try { await Send(0, -1); }
        catch (Exception) { return true; }
        return false;
    }

    [StatefulModel("Streaming::Send", nameof(FinishAfterCancel))]
    static int StopStream(int session, int chunk) => throw new TaskCanceledException();

    [ProveFails("breaks Prove.NeverCalled")]
    static async Task<bool> FinishAfterCancel()
    {
        try { await Send(0, 0); }
        catch (OperationCanceledException) { Finish(0); }
        Prove.NeverCalled("Streaming::Finish");
        return true;
    }
}

static class SpeechClient
{
    static Task<bool> Connect(int session) => throw new NotImplementedException();
    static Task<int> Send(int session, int chunk) => throw new NotImplementedException();
    static Task<int> Finish(int session) => throw new NotImplementedException();
    static int Read(int id) => -1;

    [StatefulModel("SpeechClient::Send", nameof(ResumeRead))]
    static int Save(int session, int chunk)
    {
        Prove.ModelWrite("saved", session, chunk);
        if (chunk < 0) throw new TimeoutException();
        return chunk;
    }

    [StatefulModel("SpeechClient::Read", nameof(ResumeRead))]
    static int Load(int id)
    {
        Contract.Requires(id > 0);
        return Prove.ModelRead("saved", id);
    }

    [Prove]
    static async Task<bool> ResumeRead(int n)
    {
        Prove.Assume(n > 0);
        try { await Send(n, 42); return Read(n) == 42; }
        catch (TimeoutException) { return false; }
    }

    [StatefulModel("SpeechClient::Send", nameof(Rethrow))]
    static int Timeout(int session, int chunk) => throw new TimeoutException();

    [ProveFails("await throws System.TimeoutException")]
    static async Task<bool> Rethrow()
    {
        try { await Send(1, 1); }
        catch (TimeoutException) { await Task.Yield(); throw; }
        return true;
    }

    static async Task<bool> Stream(int session)
    {
        if (!await Connect(session)) return false;
        try { await Send(session, 0); return false; }
        catch (TimeoutException)
        {
            if (await Send(session, 1) != 200) return false;
        }
        return await Finish(session) == session + 1;
    }

    [Prove]
    static async Task<bool> StreamAudio(int sessionId)
    {
        Prove.SetupSequence(
            Prove.Call("SpeechClient::Connect", sessionId).Returns(true),
            Prove.Call("SpeechClient::Send", sessionId, Prove.Any<int>()).Throws<TimeoutException>(),
            Prove.Call("SpeechClient::Send", sessionId, Prove.Between(1, 100)).Returns(200),
            Prove.Call("SpeechClient::Finish", sessionId).Returns(sessionId + 1));
        return await Stream(sessionId);
    }

    [Prove]
    static bool Captured(int sessionId)
    {
        int key = sessionId;
        Prove.Setup(Prove.Call("SpeechClient::Read", Prove.Any<int>()).Returns(sessionId + 1));
        sessionId = 0;
        int first = Read(sessionId);
        int second = Read(key);
        Prove.CalledInSequence(Prove.Call("SpeechClient::Read", Prove.Any<int>()), Prove.Call("SpeechClient::Read", key));
        return first == key + 1 && second == first;
    }

    [Prove]
    static bool Larger(int id)
    {
        Prove.Assume(id < int.MaxValue);
        Prove.Setup(Prove.Call("SpeechClient::Read", id).Returns<int>(result => result > id));
        return Read(id) > id;
    }

    [ProveFails("no possible return")]
    static bool Impossible(int id)
    {
        Prove.Setup(Prove.Call("SpeechClient::Read", id).Returns<int>(result => result > id));
        return Read(id) > id;
    }

    [ProveFails("returns false")]
    static bool TooSpecific()
    {
        Prove.Setup(Prove.Call("SpeechClient::Read", Prove.Matching<int>(i => i > 0)).Returns<int>(result => result > 0));
        return Read(1) == 1;
    }

    [ProveFails("arguments at position 2")]
    static bool BadChunk(int n)
    {
        Prove.SetupSequence(Prove.Call("SpeechClient::Read", n).Returns(1),
            Prove.Call("SpeechClient::Read", Prove.Between(1, 100)).Returns(2));
        return Read(n) + Read(101) == 3;
    }

    [ProveFails("incomplete Prove.SetupSequence")]
    static bool Missing(int n)
    {
        Prove.SetupSequence(Prove.Call("SpeechClient::Read", n).Returns(1), Prove.Call("SpeechClient::Read", n).Returns(2));
        return Read(n) == 1;
    }

    [ProveFails("unexpected call")]
    static bool Extra(int n)
    {
        Prove.SetupSequence(Prove.Call("SpeechClient::Read", n).Returns(1));
        return Read(n) == Read(n);
    }

    [Prove]
    static bool Original(int n) => Read(n) == -1;

    static bool Ready() => false;

    [Prove]
    static bool BooleanSetup()
    {
        Prove.Setup(Prove.Call("SpeechClient::Ready").Returns<bool>(result => result));
        return Ready();
    }

    [ProveFails("returns false")]
    static bool IndependentResults()
    {
        Prove.Setup(Prove.Call("SpeechClient::Read", 1).Returns<int>(result => result > 0));
        return Read(1) == Read(1);
    }

    [ProveFails("skipped: put setups in a separate spec")]
    static bool ReusableSummary()
    {
        Contract.Ensures(Contract.Result<bool>());
        Prove.Setup(Prove.Call("SpeechClient::Read", 1).Returns(42));
        return Read(1) == 42;
    }

    [StatefulModel("SpeechClient::Send", nameof(ProtectedPrecondition))]
    static int Accept(int session, int chunk) => chunk;

    [StatefulModel("SpeechClient::Read", nameof(ProtectedPrecondition))]
    static int PositiveKey(int key)
    {
        Contract.Requires(key > 0);
        return Prove.ModelRead("saved", key);
    }

    [ProveFails("breaks the Requires of SpeechClient::PositiveKey")]
    static async Task<bool> ProtectedPrecondition()
    {
        try { await Send(0, 1); return Read(0) == 0; }
        catch (Exception) { return true; }
    }

    static ValueTask<int> Flush(int id) => throw new NotImplementedException();

    [Prove]
    static async Task<bool> FlushSession(int id)
    {
        Prove.Setup(Prove.Call("SpeechClient::Flush", id).Returns(id + 1));
        return await Flush(id) == id + 1;
    }

    [Prove]
    static bool SyncRetry()
    {
        Prove.SetupSequence(Prove.Call("SpeechClient::Read", 0).Throws<TimeoutException>(),
            Prove.Call("SpeechClient::Read", 1).Returns(42));
        try { return Read(0) == 42; }
        catch (TimeoutException) { return Read(1) == 42; }
    }

    [ProveFails("incomplete Prove.SetupSequence")]
    static bool Partial(bool more)
    {
        Prove.SetupSequence(Prove.Call("SpeechClient::Read", 1).Returns(42),
            Prove.Call("SpeechClient::Read", 2).Returns(43));
        int first = Read(1);
        return !more || Read(2) == first + 1;
    }

    [ProveFails("unexpected call")]
    static async Task<bool> OutOfOrder(int id)
    {
        Prove.SetupSequence(Prove.Call("SpeechClient::Connect", id).Returns(true),
            Prove.Call("SpeechClient::Finish", id).Returns(id + 1));
        return await Finish(id) == id + 1;
    }

    [ProveFails("breaks Prove.AlwaysCalledWith")]
    static bool MissedMatch()
    {
        int first = Read(0);
        int second = Read(1);
        Prove.AlwaysCalledWith("SpeechClient::Read", Prove.Matching<int>(n => n > 0));
        return first == second;
    }

    [ProveFails("skipped: put matchers directly")]
    static bool EscapedMatcher()
    {
        int fake = Prove.Any<int>();
        return fake == 0;
    }
}

static class SetupContracts
{
    static int Get(int n) => n;

    [ProveFails("skipped: put matchers directly")]
    static bool ConditionalMatcher(bool any)
    {
        Get(1);
        Prove.CalledWith("SetupContracts::Get", any ? Prove.Any<int>() : 0);
        return true;
    }

    [ProveFails("skipped: put responses directly")]
    static bool ConditionalResponse(bool ok)
    {
        Prove.Setup(ok ? Prove.Call("SetupContracts::Get", 1).Returns(1)
            : Prove.Call("SetupContracts::Get", 1).Throws<TimeoutException>());
        return Get(1) == 1;
    }

    [ProveFails("skipped: different setup responses meet")]
    static bool ConditionalPattern(bool first)
    {
        Prove.Setup((first ? Prove.Call("SetupContracts::Get", 1)
            : Prove.Call("SetupContracts::Get", 2)).Returns(1));
        return Get(1) == 1;
    }

    [ProveFails("returns false")]
    static bool ConditionalValue(bool first)
    {
        Prove.Setup(Prove.Call("SetupContracts::Get", 1).Returns(first ? 1 : 2));
        return Get(1) == 1;
    }

    static int CheckedRead(int n)
    {
        Contract.Requires(n > 0);
        Contract.Ensures(Contract.Result<int>() == n);
        return n;
    }

    [ProveFails("breaks the Requires of SetupContracts::CheckedRead")]
    static bool InvalidSetupRead()
    {
        Prove.Setup(Prove.Call("SetupContracts::CheckedRead", Prove.Any<int>()).Returns(1));
        return CheckedRead(0) == 1;
    }

    [Prove]
    static bool ValidRead(int n)
    {
        Prove.Assume(n > 0);
        Prove.Setup(Prove.Call("SetupContracts::CheckedRead", Prove.Any<int>()).Returns(0));
        return CheckedRead(n) == 0;
    }

    [ProveFails("breaks the Requires of SetupContracts::CheckedRead")]
    static bool InvalidAttemptCaught()
    {
        Prove.Setup(Prove.Call("SetupContracts::CheckedRead", Prove.Any<int>()).Throws<TimeoutException>());
        try { return CheckedRead(0) == 1; }
        catch (TimeoutException) { return true; }
    }

    [Prove]
    static bool PredicateRetry()
    {
        Prove.SetupSequence(
            Prove.Call("SetupContracts::Get", Prove.Matching<int>(i => i > 0)).Throws<TimeoutException>(),
            Prove.Call("SetupContracts::Get", 2).Returns(42));
        try { Get(1); return false; }
        catch (TimeoutException) { return Get(2) == 42; }
    }

    [Prove]
    static bool ProtectedReturn()
    {
        Prove.Setup(Prove.Call("SetupContracts::Get", 1).Returns<int>(result => result > 0));
        try { return Get(1) > 0; }
        catch (TimeoutException) { return false; }
    }

    [ProveFails("wrong setup arguments at position 1")]
    static bool ProtectedMismatch()
    {
        Prove.Setup(Prove.Call("SetupContracts::Get", Prove.Matching<int>(i => i > 0)).Throws<TimeoutException>());
        try { Get(0); return false; }
        catch (TimeoutException) { return true; }
    }

    [ProveFails("no possible return")]
    static bool ProtectedImpossible()
    {
        Prove.Setup(Prove.Call("SetupContracts::Get", 1).Returns<int>(result => result > int.MaxValue));
        try { return Get(1) > 0; }
        catch (Exception) { return true; }
    }
}

// A proof-local namesake must not acquire the framework type's catch hierarchy.
namespace System
{
    sealed class FormatException : ArgumentException { }
}

static class AsyncSetups
{
    static Task<int> Read(int id) => throw new NotImplementedException();
    static Task<int> Send(int id) => throw new NotImplementedException();

    [ProveFails("skipped: unsupported setup exception System.FormatException")]
    static async Task<bool> LocalException()
    {
#pragma warning disable CS0436 // Deliberately select the proof-local type.
        Prove.Setup(Prove.Call("AsyncSetups::Read", 1).Throws<System.FormatException>());
#pragma warning restore CS0436
        try { await Read(1); return false; }
        catch (ArgumentException) { return false; }
        catch (Exception) { return true; }
    }

    [Prove]
    static async Task<bool> Choice(bool flag)
    {
        Prove.Setup(Prove.Call("AsyncSetups::Read", 1).Returns(flag ? 1 : 2));
        return await Read(1) == (flag ? 1 : 2);
    }

    [ProveFails("returns false")]
    static async Task<bool> WrongChoice(bool flag)
    {
        Prove.Setup(Prove.Call("AsyncSetups::Read", 1).Returns(flag ? 1 : 2));
        return await Read(1) == 1;
    }

    [ProveFails("skipped: no feasible call matched Prove.Setup")]
    static async Task<bool> DuplicateSetup()
    {
        Prove.Setup(Prove.Call("AsyncSetups::Read", 1).Returns(1));
        Prove.Setup(Prove.Call("AsyncSetups::Read", 2).Returns(2));
        return await Read(2) == 2;
    }

    [StatefulModel("AsyncSetups::Send", nameof(MixedClient))]
    static int ModelSend(int id) => id + 1;

    static async Task<int> Client(int id)
    {
        int value = await Read(id);
        return await Send(value);
    }

    [Prove]
    static async Task<bool> MixedClient(int id)
    {
        Prove.Setup(Prove.Call("AsyncSetups::Read", id).Returns(41));
        return await Client(id) == 42;
    }

    static async Task<int> RepeatedReads()
    {
        for (int i = 0; i < 2; i++)
            await Read(1);
        return await Read(1);
    }

    [ProveFails("unexpected call to AsyncSetups::Read")]
    static async Task<bool> NestedLoop()
    {
        Prove.SetupSequence(Prove.Call("AsyncSetups::Read", 1).Returns(42));
        return await RepeatedReads() == 42;
    }

    [Prove]
    static async Task<bool> SequenceChoice(bool flag)
    {
        Prove.SetupSequence(Prove.Call("AsyncSetups::Read", 1).Returns(flag ? 1 : 2),
            Prove.Call("AsyncSetups::Send", flag ? 1 : 2).Returns(42));
        int value = await Read(1);
        return await Send(value) == 42;
    }
}

static class DynamicReturns
{
    static int Read(int id) => throw new NotImplementedException();
    static bool Enabled(int id) => throw new NotImplementedException();
    static Task<int> Send(int session, int chunk) => throw new NotImplementedException();
    static int Select(bool first, int a, int b) => throw new NotImplementedException();
    static bool Verify(int x, bool ok, int y, bool retry) => throw new NotImplementedException();

    [Prove]
    static bool Increment(int n)
    {
        Prove.Setup(Prove.Call("DynamicReturns::Read", Prove.Any<int>()).Returns((int id) => id + 1));
        int a = Read(n);
        int b = Read(n + 1);
        return a == n + 1 && b == n + 2;
    }

    [ProveFails("returns false")]
    static bool DifferentCalls(int n)
    {
        Prove.Setup(Prove.Call("DynamicReturns::Read", Prove.Any<int>()).Returns((int id) => id + 1));
        return Read(n) == Read(n + 1);
    }

    [Prove]
    static bool CapturedOffset(int offset)
    {
        Prove.Setup(Prove.Call("DynamicReturns::Read", Prove.Between(1, 100)).Returns((int id) => id + offset));
        try { return Read(1) == offset + 1 && Read(100) == offset + 100; }
        catch (Exception) { return false; }
    }

    [Prove]
    static bool Positive(int n)
    {
        Prove.Setup(Prove.Call("DynamicReturns::Enabled", Prove.Any<int>()).Returns<int, bool>(id => id > 0));
        return Enabled(n) == (n > 0);
    }

    [Prove]
    static bool SelectValue(bool choose, int x, int y)
    {
        Prove.Setup(Prove.Call("DynamicReturns::Select", Prove.Any<bool>(), x, y)
            .Returns((bool first, int a, int b) => first ? a : b));
        return Select(choose, x, y) == (choose ? x : y);
    }

    [Prove]
    static bool FourArguments(int x, int y, bool retry)
    {
        Prove.Setup(Prove.Call("DynamicReturns::Verify", x, true, y, Prove.Any<bool>())
            .Returns((int a, bool ok, int b, bool again) => ok && (a == b || again)));
        return Verify(x, true, y, retry) == (x == y || retry);
    }

    static async Task<int> Client(int session, int chunk) => await Send(session, chunk);

    [Prove]
    static async Task<bool> PerChunk(int session, int chunk)
    {
        Prove.SetupSequence(
            Prove.Call("DynamicReturns::Send", session, Prove.Any<int>())
                .Returns((int id, int index) => id - index),
            Prove.Call("DynamicReturns::Send", session, Prove.Between(1, 100))
                .Returns((int id, int index) => index * 2));
        int first = await Client(session, chunk);
        int second = await Client(session, 7);
        return first == session - chunk && second == 14;
    }

    [ProveFails("wrong setup arguments")]
    static bool OutsideRange()
    {
        Prove.Setup(Prove.Call("DynamicReturns::Read", Prove.Between(1, 100)).Returns((int id) => id + 1));
        return Read(101) == 102;
    }

    [ProveFails("skipped: Returns callback must take the exact arguments")]
    static bool WrongFactoryArity()
    {
        Prove.Setup(Prove.Call("DynamicReturns::Read", 1).Returns((int x, int y) => x + y));
        return Read(1) == 1;
    }

    [ProveFails("skipped: Returns callback must take the exact arguments")]
    static bool WrongParameter()
    {
        Prove.Setup(Prove.Call("DynamicReturns::Read", 1).Returns((bool flag) => flag ? 1 : 0));
        return Read(1) == 1;
    }

    [ProveFails("skipped: wrong setup result type")]
    static bool WrongResult()
    {
        Prove.Setup(Prove.Call("DynamicReturns::Enabled", 1).Returns((int x) => x + 1));
        return Enabled(1);
    }

    [ProveFails("skipped: use a pure scalar expression")]
    static bool DiscardInput(int n)
    {
        Prove.Setup(Prove.Call("DynamicReturns::Read", Prove.Any<int>())
            .Returns((int id) => { Prove.Assume(id > 0); return id; }));
        return Read(n) > 0;
    }

    static int Guarded(int id)
    {
        Contract.Requires(id > 0);
        return id;
    }

    [ProveFails("breaks the Requires of DynamicReturns::Guarded")]
    static bool InvalidRequest()
    {
        Prove.Setup(Prove.Call("DynamicReturns::Guarded", Prove.Any<int>()).Returns((int id) => id + 1));
        return Guarded(0) == 1;
    }

    static bool Flip(bool input) => throw new NotImplementedException();

    [Prove]
    static bool Negate(bool input)
    {
        Prove.Setup(Prove.Call("DynamicReturns::Flip", Prove.Any<bool>()).Returns<bool, bool>(flag => !flag));
        return Flip(input) != input;
    }

    [ProveFails("skipped: use a pure scalar expression")]
    static bool WriteCapture()
    {
        int count = 0;
        Prove.Setup(Prove.Call("DynamicReturns::Read", 1).Returns((int id) => id + ++count));
        return Read(1) == 2;
    }
}

static class ConditionalThrows
{
    static int Read(int id) => throw new NotImplementedException();
    static Task<int> Send(int session, int chunk) => throw new NotImplementedException();
    static bool Check(int id, bool canceled) => throw new NotImplementedException();

    [Prove]
    static bool ReadOrThrow(int n)
    {
        Prove.Setup(Prove.Call("ConditionalThrows::Read", Prove.Any<int>())
            .ThrowsWhen<ArgumentException>(id => id < 0)
            .Returns((int id) => id + 1));
        try
        {
            int value = Read(n);
            return n >= 0 && value == n + 1;
        }
        catch (ArgumentException) { return n < 0; }
    }

    [ProveFails("throws System.ArgumentException")]
    static bool Unhandled(int n)
    {
        Prove.Setup(Prove.Call("ConditionalThrows::Read", Prove.Any<int>())
            .ThrowsWhen<ArgumentException>(id => id < 0).Returns(42));
        return Read(n) == 42;
    }

    [Prove]
    static bool Reuse(int threshold)
    {
        Prove.Setup(Prove.Call("ConditionalThrows::Read", Prove.Any<int>())
            .ThrowsWhen<TimeoutException>(id => id == threshold).Returns(42));
        try { Read(threshold); return false; }
        catch (TimeoutException)
        {
            int next = Read(threshold + 1);
            Prove.CalledExactly("ConditionalThrows::Read", 2);
            return next == 42;
        }
    }

    [Prove]
    static bool AllowedResult(int n)
    {
        Prove.Setup(Prove.Call("ConditionalThrows::Read", n)
            .ThrowsWhen<OverflowException>(id => id == int.MaxValue)
            .Returns<int>(result => result > n));
        try { return Read(n) > n; }
        catch (OverflowException) { return n == int.MaxValue; }
    }

    [ProveFails("no possible return")]
    static bool ImpossibleResult(int n)
    {
        Prove.Setup(Prove.Call("ConditionalThrows::Read", n)
            .ThrowsWhen<OverflowException>(id => id < 0)
            .Returns<int>(result => result > n));
        try { return Read(n) > n; }
        catch (Exception) { return true; }
    }

    [Prove]
    static bool MixedTypes(int n, bool canceled)
    {
        Prove.Setup(Prove.Call("ConditionalThrows::Check", n, Prove.Any<bool>())
            .ThrowsWhen<OperationCanceledException, int, bool>((id, stop) => id < 0 || stop)
            .Returns(true));
        try { return Check(n, canceled) && n >= 0 && !canceled; }
        catch (OperationCanceledException) { return n < 0 || canceled; }
    }

    [Prove]
    static async Task<bool> SendOrRetry(int session, int chunk)
    {
        Prove.SetupSequence(
            Prove.Call("ConditionalThrows::Send", session, Prove.Any<int>())
                .ThrowsWhen<TimeoutException>((id, index) => index < id)
                .Returns((int id, int index) => index - id),
            Prove.Call("ConditionalThrows::Send", session, 1).Returns(200));
        bool failed;
        try
        {
            int sent = await Send(session, chunk);
            if (sent != chunk - session) return false;
            failed = false;
        }
        catch (TimeoutException) { failed = true; }
        int last = await Send(session, 1);
        Prove.CalledExactly("ConditionalThrows::Send", 2);
        return last == 200 && failed == (chunk < session);
    }

    [ProveFails("await throws System.TimeoutException")]
    static async Task<bool> WrongCatch(int n)
    {
        Prove.Setup(Prove.Call("ConditionalThrows::Send", 0, n)
            .ThrowsWhen<TimeoutException>((session, chunk) => chunk == 0).Returns(1));
        try { return await Send(0, n) == 1; }
        catch (ArgumentException) { return true; }
    }

    static int RequirePositive(int id)
    {
        Contract.Requires(id > 0);
        return id;
    }

    [ProveFails("breaks the Requires of ConditionalThrows::RequirePositive")]
    static bool BadPrecondition()
    {
        Prove.Setup(Prove.Call("ConditionalThrows::RequirePositive", Prove.Any<int>())
            .ThrowsWhen<ArgumentException>(id => id <= 0).Returns(1));
        try { return RequirePositive(0) == 1; }
        catch (Exception) { return true; }
    }

    [ProveFails("wrong setup arguments")]
    static bool BadMatch()
    {
        Prove.Setup(Prove.Call("ConditionalThrows::Read", Prove.Between(1, 10))
            .ThrowsWhen<ArgumentException>(id => id < 0).Returns(1));
        try { return Read(-1) == 1; }
        catch (Exception) { return true; }
    }

    [ProveFails("skipped: follow ThrowsWhen with Returns")]
    static bool MissingReturn()
    {
        Prove.Setup(Prove.Call("ConditionalThrows::Read", 1).ThrowsWhen<TimeoutException>(id => id < 0));
        return Read(1) == 0;
    }

    [ProveFails("skipped: follow ThrowsWhen with Returns")]
    static bool DetachedCondition()
    {
        var step = Prove.Call("ConditionalThrows::Read", -1);
        step.ThrowsWhen<ArgumentException>(id => id < 0);
        Prove.Setup(step.Returns(42));
        return Read(-1) == 42;
    }

    [ProveFails("skipped: unsupported setup exception System.FormatException")]
    static bool ShadowException()
    {
#pragma warning disable CS0436 // Same name, different exception hierarchy.
        Prove.Setup(Prove.Call("ConditionalThrows::Read", -1)
            .ThrowsWhen<System.FormatException>(id => id < 0).Returns(42));
#pragma warning restore CS0436
        try { return Read(-1) == 42; }
        catch (ArgumentException) { return false; }
        catch (Exception) { return true; }
    }

    [Prove]
    static async Task<bool> ChoiceOfValue(int n, bool flag)
    {
        Prove.Setup(Prove.Call("ConditionalThrows::Send", 0, n)
            .ThrowsWhen<TimeoutException>((session, chunk) => chunk < 0).Returns(flag ? 1 : 2));
        try { return await Send(0, n) == (flag ? 1 : 2) && n >= 0; }
        catch (TimeoutException) { return n < 0; }
    }

    [ProveFails("skipped: ThrowsWhen callback must take the exact arguments")]
    static bool BadCondition()
    {
        Prove.Setup(Prove.Call("ConditionalThrows::Read", 1)
            .ThrowsWhen<ArgumentException, bool>(bad => bad).Returns(1));
        return Read(1) == 1;
    }

    [ProveFails("skipped: use a pure scalar expression")]
    static bool ConditionAssumption(int n)
    {
        Prove.Setup(Prove.Call("ConditionalThrows::Read", n)
            .ThrowsWhen<TimeoutException>(id => { Prove.Assume(id > 0); return false; }).Returns(1));
        return Read(n) == 1 && n > 0;
    }
}

static class Alternatives
{
    static int Read(int id) => throw new NotImplementedException();
    static Task<int> Send(int session, int chunk) => throw new NotImplementedException();
    static bool Switch(bool enabled) => throw new NotImplementedException();

    [Prove]
    static async Task<bool> AudioRules(int session, int chunk)
    {
        Prove.Assume(chunk >= 0 && chunk <= 100);
        Prove.Setup(Prove.Call("Alternatives::Send", session, 0).Returns(200));
        Prove.Setup(Prove.Call("Alternatives::Send", session, 1).Returns(202));
        Prove.Setup(Prove.Call("Alternatives::Send", session, Prove.Between(2, 100)).Throws<TimeoutException>());
        try
        {
            int status = await Send(session, chunk);
            return chunk == 0 && status == 200 || chunk == 1 && status == 202;
        }
        catch (TimeoutException) { return chunk >= 2; }
    }

    [Prove]
    static bool Reordered(int n)
    {
        Prove.Setup(Prove.Call("Alternatives::Read", n).Returns(42));
        Prove.Setup(Prove.Call("Alternatives::Read", n + 1).Returns((int id) => id - 1));
        int first = Read(n + 1);
        int second = Read(n);
        int last = Read(n + 1);
        Prove.CalledExactly("Alternatives::Read", 3);
        return first == n && second == 42 && last == n;
    }

    [Prove]
    static bool BySign(int n)
    {
        Prove.Setup(Prove.Call("Alternatives::Read", Prove.Matching<int>(x => x < 0)).Returns(-1));
        Prove.Setup(Prove.Call("Alternatives::Read", Prove.Between(0, int.MaxValue))
            .ThrowsWhen<OverflowException>(x => x == int.MaxValue).Returns<int>(r => r > n));
        try
        {
            int value = Read(n);
            return n < 0 ? value == -1 : value > n;
        }
        catch (OverflowException) { return n == int.MaxValue; }
    }

    [Prove]
    static bool BothFlags(bool flag)
    {
        Prove.Setup(Prove.Call("Alternatives::Switch", true).Returns(false));
        Prove.Setup(Prove.Call("Alternatives::Switch", false).Returns(true));
        return Switch(flag) == !flag;
    }

    [Prove]
    static async Task<bool> AsyncVariants(bool flag, bool first)
    {
        Prove.Setup(Prove.Call("Alternatives::Send", 0, Prove.Any<int>()).Returns(flag ? 1 : 2));
        Prove.Setup(Prove.Call("Alternatives::Send", 1, Prove.Any<int>()).Returns(3));
        int result = await Send(first ? 0 : 1, 4);
        return result == (first ? (flag ? 1 : 2) : 3);
    }

    [ProveFails("overlapping setups for Alternatives::Read")]
    static bool OverlappingBounds()
    {
        Prove.Setup(Prove.Call("Alternatives::Read", Prove.Between(0, 5)).Returns(1));
        Prove.Setup(Prove.Call("Alternatives::Read", Prove.Between(5, 10)).Returns(2));
        return Read(1) == 1 && Read(9) == 2;
    }

    [ProveFails("overlapping setups for Alternatives::Read")]
    static bool SymbolicOverlap(int n)
    {
        Prove.Setup(Prove.Call("Alternatives::Read", n).Returns(1));
        Prove.Setup(Prove.Call("Alternatives::Read", Prove.Matching<int>(x => x < 0)).Returns(1));
        return Read(n) == 1;
    }

    [ProveFails("no matching setup for Alternatives::Read")]
    static bool Uncovered(int n)
    {
        Prove.Setup(Prove.Call("Alternatives::Read", Prove.Matching<int>(x => x < 0)).Returns(1));
        Prove.Setup(Prove.Call("Alternatives::Read", Prove.Matching<int>(x => x > 0)).Returns(2));
        try { return Read(n) > 0; }
        catch (Exception) { return true; }
    }

    [ProveFails("skipped: no feasible call matched Prove.Setup")]
    static bool InfeasibleRule(int n)
    {
        Prove.Assume(n > 10);
        Prove.Setup(Prove.Call("Alternatives::Read", 0).Returns(1));
        Prove.Setup(Prove.Call("Alternatives::Read", 1).Returns(2));
        return Read(n > 5 ? 1 : 0) == 2;
    }

    [ProveFails("unused Prove.Setup")]
    static bool NoCall(bool skip)
    {
        Prove.Setup(Prove.Call("Alternatives::Read", 0).Returns(1));
        Prove.Setup(Prove.Call("Alternatives::Read", 1).Returns(2));
        return skip || Read(0) + Read(1) == 3;
    }

    [ProveFails("declare all setups before the first call")]
    static bool LateRule()
    {
        Prove.Setup(Prove.Call("Alternatives::Read", 0).Returns(1));
        int first = Read(0);
        Prove.Setup(Prove.Call("Alternatives::Read", 1).Returns(2));
        return first + Read(1) == 3;
    }

    static int ReadFlag(int n, bool flag) => throw new NotImplementedException();

    [ProveFails("overlapping arguments = (-5, true)")]
    static bool OverlappingTuple()
    {
        Prove.Setup(Prove.Call("Alternatives::ReadFlag", -5, Prove.Any<bool>()).Returns(1));
        Prove.Setup(Prove.Call("Alternatives::ReadFlag", Prove.Between(-10, -1), true).Returns(2));
        return ReadFlag(-5, false) == 1 && ReadFlag(-6, true) == 2;
    }

    [ProveFails("returns false")]
    static bool WrongStatus(int n)
    {
        Prove.Setup(Prove.Call("Alternatives::Read", Prove.Matching<int>(x => x < 0)).Returns(1));
        Prove.Setup(Prove.Call("Alternatives::Read", Prove.Matching<int>(x => x >= 0)).Returns(2));
        return Read(n) == 1;
    }

    [ProveFails("skipped: use one SetupSequence per target")]
    static bool MixedSequence()
    {
        Prove.Setup(Prove.Call("Alternatives::Read", 0).Returns(1));
        Prove.SetupSequence(Prove.Call("Alternatives::Read", 1).Returns(2));
        return Read(0) + Read(1) == 3;
    }
}

static class AsyncRetries
{
    static Task<bool> Send(int session, int chunk) => throw new NotImplementedException();

    static async Task<bool> Retry(int session, int chunk, int attempts)
    {
        for (int i = 0; i < attempts; i++)
        {
            try { return await Send(session, chunk); }
            catch (TimeoutException) { }
        }
        return false;
    }

    [Prove]
    static async Task<bool> ThirdAttempt(int session, int chunk)
    {
        Prove.SetupSequence(
            Prove.Call("AsyncRetries::Send", session, chunk).Throws<TimeoutException>(),
            Prove.Call("AsyncRetries::Send", session, chunk).Throws<TimeoutException>(),
            Prove.Call("AsyncRetries::Send", session, chunk).Returns(true));
        bool sent = await Retry(session, chunk, 3);
        Prove.CalledExactly("AsyncRetries::Send", 3);
        return sent;
    }

    [Prove]
    static async Task<bool> StopOnSuccess(int session)
    {
        Prove.Setup(Prove.Call("AsyncRetries::Send", session, 0).Returns(true));
        bool sent = await Retry(session, 0, 3);
        Prove.CalledExactlyOnce("AsyncRetries::Send");
        return sent;
    }

    [Prove]
    static async Task<bool> Exhausted(int session)
    {
        Prove.Setup(Prove.Call("AsyncRetries::Send", session, 0).Throws<TimeoutException>());
        bool sent = await Retry(session, 0, 3);
        Prove.CalledExactly("AsyncRetries::Send", 3);
        return !sent;
    }

    [ProveFails("unexpected call to AsyncRetries::Send")]
    static async Task<bool> FourthAttempt(int session)
    {
        Prove.SetupSequence(
            Prove.Call("AsyncRetries::Send", session, 0).Throws<TimeoutException>(),
            Prove.Call("AsyncRetries::Send", session, 0).Throws<TimeoutException>(),
            Prove.Call("AsyncRetries::Send", session, 0).Throws<TimeoutException>());
        return !await Retry(session, 0, 4);
    }

    [ProveFails("wrong setup arguments at position 2")]
    static async Task<bool> ChangedChunk(int session)
    {
        Prove.SetupSequence(
            Prove.Call("AsyncRetries::Send", session, 0).Throws<TimeoutException>(),
            Prove.Call("AsyncRetries::Send", session, 0).Returns(true));
        for (int i = 0; i < 2; i++)
        {
            try { return await Send(session, i); }
            catch (TimeoutException) { }
        }
        return false;
    }

    [Prove]
    static async Task<bool> SymbolicLimit(int n)
    {
        Prove.Assume(n >= 1 && n <= 3);
        Prove.Setup(Prove.Call("AsyncRetries::Send", 1, Prove.Between(0, 2)).Returns(true));
        for (int i = 0; i < n; i++)
            if (!await Send(1, i)) return false;
        if (n == 1) Prove.CalledExactlyOnce("AsyncRetries::Send");
        else if (n == 2) Prove.CalledExactly("AsyncRetries::Send", 2);
        else Prove.CalledExactly("AsyncRetries::Send", 3);
        return true;
    }

    [ProveFails("skipped: exceeded 32 backward branches")]
    static async Task<bool> OpenLimit(int n)
    {
        Prove.Assume(n > 0);
        Prove.Setup(Prove.Call("AsyncRetries::Send", 1, 0).Throws<TimeoutException>());
        return !await Retry(1, 0, n);
    }

    [Prove]
    static async Task<bool> LastAllowed()
    {
        Prove.Setup(Prove.Call("AsyncRetries::Send", 1, 0).Throws<TimeoutException>());
        bool sent = await Retry(1, 0, 32);
        Prove.CalledExactly("AsyncRetries::Send", 32);
        return !sent;
    }

    [ProveFails("skipped: call tracking and stateful models do not support async loop induction")]
    static async Task<bool> Induction()
    {
        Prove.Setup(Prove.Call("AsyncRetries::Send", 1, 0).Returns(true));
        for (int i = 0; i < 2; i++)
        {
            Prove.Invariant(i >= 0);
            await Send(1, 0);
        }
        return true;
    }

    [StatefulModel("AsyncRetries::Send", nameof(StateAcrossAttempts))]
    static bool RetryModel(int session, int chunk)
    {
        int attempts = Prove.ModelRead("attempts", session);
        Prove.ModelWrite("attempts", session, attempts + 1);
        if (attempts < 2) throw new TimeoutException();
        return attempts == 2;
    }

    [Prove]
    static async Task<bool> StateAcrossAttempts(int session) => await Retry(session, 0, 3);

    [ProveFails("breaks Prove.CalledExactlyOnce")]
    static async Task<bool> DuplicateAfterSuccess(int session)
    {
        Prove.Setup(Prove.Call("AsyncRetries::Send", session, 0).Returns(true));
        for (int i = 0; i < 2; i++) await Send(session, 0);
        Prove.CalledExactlyOnce("AsyncRetries::Send");
        return true;
    }
}

static class TrackedLoops
{
    static void Log(int index) { }

    [Prove]
    static async Task<bool> YieldBetweenAttempts()
    {
        for (int i = 0; i < 3; i++)
        {
            Log(i);
            await Task.Yield();
        }
        Prove.CalledInSequence(Prove.Call("TrackedLoops::Log", 0),
            Prove.Call("TrackedLoops::Log", 1), Prove.Call("TrackedLoops::Log", 2));
        return true;
    }

    [Prove]
    static async Task<bool> ZeroAttempts(int n)
    {
        Prove.Assume(n <= 0);
        for (int i = 0; i < n; i++)
        {
            Log(i);
            await Task.Yield();
        }
        Prove.NeverCalled("TrackedLoops::Log");
        return true;
    }
}

sealed class RetryStatus
{
    int status;
    static Task<int> Send(int chunk) => throw new NotImplementedException();

    static async Task<int> Update(RetryStatus state)
    {
        for (int i = 0; i < 2; i++)
        {
            int code = await Send(i);
            if (code == 200)
            {
                state.status = code;
                return code;
            }
        }
        return 0;
    }

    [ProveFails("returns false")]
    public async Task<bool> StaleAfterRetry()
    {
        Prove.SetupSequence(Prove.Call("RetryStatus::Send", 0).Returns(503),
            Prove.Call("RetryStatus::Send", 1).Returns(200));
        int result = await Update(this);
        return status == result;
    }

    [Prove]
    public async Task<bool> ReturnedStatus()
    {
        Prove.SetupSequence(Prove.Call("RetryStatus::Send", 0).Returns(503),
            Prove.Call("RetryStatus::Send", 1).Returns(200));
        int result = await Update(this);
        Prove.CalledExactly("RetryStatus::Send", 2);
        return result == 200;
    }
}
