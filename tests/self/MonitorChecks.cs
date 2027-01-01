static class MonitorChecks
{
    const int Gate = 7, Other = 31;

    // Build the same logical state in either order to check schedule equality.
    public static MonitorState Hold(int owner, int depth, bool otherFirst = false)
    {
        var state = MonitorState.Empty;
        void Acquire(int gate, int worker) =>
            (state, _) = state.Step(MonitorCall.NewEnter(false), gate, worker);

        if (otherFirst) Acquire(Other, 0);
        for (int i = 0; i < depth; i++) Acquire(Gate, owner);
        if (!otherFirst) Acquire(Other, 0);
        return state;
    }

    public static void Run()
    {
        const string prefix = "System.Threading.Monitor::";
        (string Signature, MonitorCall Call, bool Writes, bool Returns)[] calls =
        [
            ("Enter(Object)Void", MonitorCall.NewEnter(false), false, false),
            ("Enter(Object,Boolean&)Void", MonitorCall.NewEnter(true), true, false),
            ("TryEnter(Object)Boolean", MonitorCall.NewTryEnter(false), false, true),
            ("TryEnter(Object,Boolean&)Void", MonitorCall.NewTryEnter(true), true, false),
            ("Exit(Object)Void", MonitorCall.Exit, false, false),
            ("IsEntered(Object)Boolean", MonitorCall.CheckOwner, false, false)
        ];
        if (!MonitorCall.Decode(null).IsUnsupported ||
            !MonitorCall.Decode(prefix + "TryEnter(Object,Int32)Boolean").IsUnsupported ||
            !MonitorCall.Decode("Other.Monitor::Enter(Object)Void").IsUnsupported)
            throw new Exception("Accepted an unsupported monitor signature");

        int checks = 0;
        foreach (var (signature, expected, writes, returns) in calls)
        {
            var call = MonitorCall.Decode(prefix + signature);
            if (!call.Equals(expected) || call.WritesFlag != writes || call.ReturnsSuccess != returns)
                throw new Exception($"Wrong monitor overload for {signature}");

            for (int stack = 0; stack <= 4; stack++)
            {
                int index = stack - (writes ? 2 : 1);
                if (call.BlockingGate(stack) != (expected.IsEnter && index >= 0 ? index : (int?)null))
                    throw new Exception($"Wrong blocking operand for {signature} at stack depth {stack}");
            }

            for (int owner = -1; owner < 4; owner++)
            for (int depth = owner < 0 ? 0 : 1; depth <= (owner < 0 ? 0 : 4); depth++)
            for (int worker = 0; worker < 4; worker++)
            {
                var before = Hold(owner, depth);
                bool mine = owner == worker, busy = owner >= 0 && !mine;
                var wait = before.WaitingOn(Gate, worker);
                if (wait.HasValue != busy || busy && (!wait.Value.IsWaiting ||
                    wait.Value.Gate != Gate || wait.Value.Owner != owner))
                    throw new Exception("Wrong monitor wait edge");

                var (after, effect) = before.Step(call, Gate, worker);
                int next = depth;
                bool correct;
                if (call.IsCheckOwner) correct = effect.IsOwnership && effect.Mine == mine;
                else if (call.IsExit)
                {
                    correct = mine ? effect.IsReleased : effect.IsInvalidExit;
                    if (mine) next--;
                }
                else if (busy) correct = call.IsEnter ? effect.IsBlocked : effect.IsUnavailable;
                else
                {
                    correct = effect.IsAcquired;
                    next++;
                }

                int holder = next == 0 ? -1 : depth == 0 ? worker : owner;
                var expectedState = Hold(holder, next, otherFirst: true);
                for (int observer = 0; observer < 4; observer++)
                {
                    var held = after.HeldBy(observer);
                    correct &= observer == holder ? held?.Gate == Gate && held?.Depth == next
                        : observer == 0 ? held is { Gate: Other, Depth: 1 } : held == null;
                }
                if (!correct || !after.Equals(expectedState) || !before.Equals(Hold(owner, depth)))
                    throw new Exception($"Wrong {signature} for worker {worker}, owner {owner}, depth {depth}");
                checks++;
            }
        }
        Console.WriteLine($"ok   {checks} monitor transitions with a second gate");
    }
}
