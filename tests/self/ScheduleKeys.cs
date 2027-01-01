using System.Collections.Immutable;
using Microsoft.FSharp.Core;
using Key = DotNetProve.Core.ScheduleKey<ScheduleKeys.Frame, string, string>;
using Slot = DotNetProve.Core.Worker<ScheduleKeys.Frame, string>;

static class ScheduleKeys
{
    internal sealed record Frame(object Code, Frame? Parent = null, int Pc = 10, int BackEdges = 1)
    {
        public string[] Args { get; init; } = ["a", "b"];
        public string[] Locals { get; init; } = ["local"];
        public List<string> Stack { get; init; } = ["x", "y"];
        public ImmutableStack<int> Finally { get; init; } = ImmutableStack.Create(1, 2);
        public FrameKind<string> Kind { get; init; } = FrameKind<string>.Synchronous;

        public FrameView<Frame, string> View => new(Code,
            Parent is null ? default : FSharpValueOption<Frame>.Some(Parent),
            Pc, BackEdges, Args, Locals, Stack, Finally, Kind);
    }

    public static void Run()
    {
        IEqualityComparer<Key> comparer = new ScheduleComparer<Frame, string, string>(f => f.View);
        var code = new string('c', 1);
        var spec = new Frame(code);
        var frame = new Frame(code, new Frame(code));
        var memory = ImmutableDictionary<int, string>.Empty.Add(1, "a").Add(2, "b");
        var locks = ImmutableDictionary<int, MonitorHold>.Empty.Add(7, new(0, 2));
        var slots = ImmutableArray.Create(Slot.Start(frame), Slot.Finish("ticket"));
        var key = new Key(spec, 1, "path", memory, locks, slots);
        Key With(Frame f) => new(spec, 1, "path", memory, locks, slots.SetItem(0, Slot.Start(f)));
        int checks = 0;

        void Compare(Key a, Key b, bool same, string field)
        {
            var visited = new HashSet<Key>(comparer) { a };
            if (comparer.Equals(a, b) != same || comparer.Equals(b, a) != same ||
                visited.Add(b) == same || same && comparer.GetHashCode(a) != comparer.GetHashCode(b))
                throw new Exception($"Wrong schedule equivalence for {field}");
            checks++;
        }

        // Equal contents can arrive through independent allocations.
        var copy = new Key(spec, 1, new string("path".ToCharArray()),
            ImmutableDictionary<int, string>.Empty.Add(2, "b").Add(1, "a"),
            ImmutableDictionary<int, MonitorHold>.Empty.Add(7, new(0, 2)),
            [Slot.Start(new Frame(code, new Frame(code))), Slot.Finish(new string("ticket".ToCharArray()))]);
        Compare(key, copy, true, "reconstructed state");
        Compare(key, new(spec with { }, 1, "path", memory, locks, slots), false, "spec identity");
        Compare(key, new(spec, 0, "path", memory, locks, slots), false, "sleeping");
        Compare(key, new(spec, 1, "other", memory, locks, slots), false, "path");
        Compare(key, new(spec, 1, "path", memory.SetItem(1, "c"), locks, slots), false, "memory version");
        Compare(key, new(spec, 1, "path", memory, locks.SetItem(7, new(1, 2)), slots), false, "owner");
        Compare(key, new(spec, 1, "path", memory, locks.SetItem(7, new(0, 1)), slots), false, "depth");
        Compare(key, new(spec, 1, "path", memory, locks, slots.Add(default)), false, "worker count");
        Compare(key, new(spec, 1, "path", memory, locks, [slots[1], slots[0]]), false, "worker order");
        Compare(key, new(spec, 1, "path", memory, locks, [default, slots[1]]), false, "void vs running");
        Compare(key, new(spec, 1, "path", memory, locks, [slots[0], default]), false, "void vs result");
        Compare(key, new(spec, 1, "path", memory, locks, [slots[0], Slot.Finish("other")]), false, "ticket");

        Compare(key, With(frame with { Code = new string('c', 1) }), false, "code identity");
        Compare(key, With(frame with { Pc = 11 }), false, "pc");
        Compare(key, With(frame with { BackEdges = 0 }), false, "loop budget");
        Compare(key, With(frame with { Args = ["b", "a"] }), false, "arguments");
        Compare(key, With(frame with { Locals = ["other"] }), false, "locals");
        Compare(key, With(frame with { Stack = ["y", "x"] }), false, "evaluation stack");
        Compare(key, With(frame with { Finally = ImmutableStack.Create(2, 1) }), false, "cleanup order");
        Compare(key, With(frame with { Parent = null }), false, "parent");
        Compare(key, With(frame with { Parent = new Frame(code, Pc: 11) }), false, "caller pc");

        var fields = ImmutableDictionary<string, string>.Empty.Add("x", "1");
        AsyncPhase<string> running = default;
        var yielding = running.TrySuspend(true).Value;
        var resuming = yielding.TryReturnFromYield(true).Value;
        Key Machine(AsyncPhase<string> phase, ImmutableDictionary<string, string> saved) =>
            With(frame with { Kind = FrameKind<string>.NewAsync(phase, saved) });
        Compare(key, Machine(running, ImmutableDictionary<string, string>.Empty), false, "machine presence");
        Compare(Machine(running, fields), Machine(running, fields.SetItem("x", "2")), false, "hoisted value");
        Compare(Machine(running, fields), Machine(running, fields.Remove("x").Add("y", "1")), false, "field name");
        Compare(Machine(yielding, fields), Machine(resuming, fields), false, "resume");
        Compare(Machine(running.TryComplete(true, "a").Value, fields),
            Machine(running.TryComplete(true, "b").Value, fields), false, "task result");
        Compare(Machine(resuming, fields), Machine(resuming,
            ImmutableDictionary<string, string>.Empty.Add("x", "1")), true, "resumed copy");
        Console.WriteLine($"ok   {checks} schedule key comparisons and visited set lookups");
    }
}
