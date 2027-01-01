using System;
using System.Numerics;

// Independent runtime oracles for the code whose IL is checked by the prover.
// Exercise the boundary between a proved caller and the helpers it consumes.
static class CompositionChecks
{
    static void Check(bool condition, string what)
    {
        if (!condition) throw new Exception($"Inconsistent {what}");
    }

    static void TimeMembers()
    {
        Check(TimeSignatures.IsKnown("System.TimeSpan::FromDays(Int32)System.TimeSpan") &&
            TimeSignatures.IsKnown("System.TimeSpan::FromDays(Double)System.TimeSpan") &&
            !TimeSignatures.IsKnown("System.TimeSpan::FromDays(Int64)System.TimeSpan") &&
            !TimeSignatures.IsKnown("System.TimeSpan::FromDays"), "time overloads");
        Check(TimeSignatures.IsKnown("System.DateTimeOffset::.ctor(Int64,System.TimeSpan)Void") &&
            !TimeSignatures.IsKnown("System.DateTimeOffset::.ctor(System.TimeSpan,Int64)Void"), "offset constructor");
        foreach (var (unit, ticks) in new[] {
            ("Day", TimeSpan.TicksPerDay), ("Hour", TimeSpan.TicksPerHour),
            ("Minute", TimeSpan.TicksPerMinute), ("Second", TimeSpan.TicksPerSecond),
            ("Millisecond", TimeSpan.TicksPerMillisecond) })
        {
            foreach (string prefix in new[] { "From", "Add", "get_", "get_Total" })
                Check(TimeUnits.TicksPer(prefix + unit + "s") == ticks, "time unit " + unit);
            if (unit != "Day")
                Check(TimeUnits.TicksPer("get_" + unit) == ticks, "date component " + unit);
        }
    }

    static void ProductQueries()
    {
        var query = new ProductQuery();
        string script = "";
        void Add(string name, string op, string left, string right, bool constant = false)
        {
            string sort = op == "bvsle" ? "Bool" : "(_ BitVec 32)";
            script += $"(define-fun {name} () {sort} (";
            query.Record(script.Length, name, new ProductTerm(op, 32, left, right, constant));
            script += $"{op} {left} {right}))\n";
        }

        Add("p", "bvmul", "a", "b");
        Check(query.Materialize(script) == "(declare-const p (_ BitVec 32))\n(assert (= p (bvmul a b)))\n",
            "product materialization");
        Add("q", "bvmul", "c", "d");
        Add("r", "bvsle", "p", "q");
        Check(query.TryCoarse && query.HasOrder && query.Work == 5_000_000, "paired product budget");
        string normal = query.Abstract(script);
        Check(normal.Contains("(product_32 a b)") && normal.Contains("(define-fun r () Bool (bvsle p q))") &&
            normal.Contains("(bvule c (_ bv32767 32))") && normal.Contains("(bvule a (_ bv32767 32))") &&
            normal.Contains("(and (bvsge q (_ bv0 32)) (bvsle q p))") &&
            normal.Contains("(and (bvsge p (_ bv0 32)) (bvsle p q))"), "both product bounds");
        string coarse = query.Abstract(script, coarse: true);
        Check(coarse.Contains("(not (less_32 b a))") && coarse.Contains("(bvsle_of_32 p q)") &&
            !coarse.Contains("(assert (=>"), "coarse product order");
        Add("s", "bvmul", "p", "(_ bv3 32)", true);
        Check(!query.TryCoarse && query.Work == 2_000_000, "constant stride");
        string incomplete = script[..^1];
        Check(query.Materialize(incomplete) == incomplete, "discard partial rewrites");
    }

    public static void Run()
    {
        ProductQueries();
        TimeMembers();
        // Sign-extend two 8-bit operands by interpreting them as CLR sbytes.
        // The interpreter must keep both exceptional pairs symbolic.
        for (int x = -128; x <= 127; x++)
        for (int y = -128; y <= 127; y++)
        {
            ulong a = unchecked((byte)x), b = unchecked((byte)y);
            Check(ConstantEvaluator.SignedComparison("bvslt", a, b, 8) == (x < y), "signed order");
            Check(ConstantEvaluator.UnsignedComparison("bvuge", a, b) == (a >= b), "unsigned order");
            bool fold = ConstantBits.CanFoldSignedDivision(a, b, 8);
            Check(fold == (y != 0 && !(x == -128 && y == -1)), "division domain");
            if (!fold) continue;
            long left = ConstantBits.SignExtend(a, 8), right = ConstantBits.SignExtend(b, 8);
            Check(unchecked((long)ConstantEvaluator.SignedDivision(left, right, false)) == x / y, "signed quotient");
            Check(unchecked((long)ConstantEvaluator.SignedDivision(left, right, true)) == x % y, "signed remainder");
        }

        for (int width = 1; width <= 64; width++)
        {
            BigInteger modulus = BigInteger.One << width;
            ulong word = ConstantEvaluator.Normalize(0xa5a5a5a5a5a5a5a5, width);
            BigInteger signed = word >= modulus / 2 ? word - modulus : word;
            for (int count = 0; count <= 65; count++)
            {
                ulong Shift(string op) => ConstantEvaluator.Shift(word, (ulong)count, width, op);
                Check(Shift("bvshl") == (ulong)(((BigInteger)word << count) % modulus), "left shift");
                Check(Shift("bvlshr") == (ulong)((BigInteger)word >> count), "logical shift");
                Check(unchecked((long)Shift("bvashr")) == signed >> count, "signed shift");
            }
        }

        // Decode from both the opcode and the byte after the count. A
        // truncated switch cannot advance the reader or allocate its table.
        foreach (int length in new[] { 5, 9, 257, int.MaxValue })
        foreach (uint count in new[] { 0U, 1U, 63U, 64U, 536870910U, 536870911U, uint.MaxValue })
        {
            long end = 5L + 4L * count;
            long expected = end <= length ? end : -1;
            Check(IlOperands.SwitchEnd(5, count, length) == expected, "switch operand size");
            Check(IlOperands.SwitchInstructionEnd(0, count, length) == expected, "switch length");
            Check(InstructionStream.TableEnd(5, count, length) == expected, "switch table reader");
            Check(InstructionStream.Next(0, 0x45, count, length) == expected, "switch validator");
        }
        for (int operand = 0; operand <= 255; operand++)
        {
            int signed = unchecked((sbyte)operand);
            Check(IlOperands.DirectTarget(128, operand, true, 256) == 128 + signed, "short branch");
        }

        // Enumerate predecessors directly instead of constructing a mask
        // by shifting all lower bits into place.
        for (int runnable = 0; runnable < 16; runnable++)
        for (int asleep = 0; asleep < 16; asleep++)
        for (int worker = 0; worker < 4; worker++)
        {
            bool Ready(int i) => ((runnable >> i) & 1) == 1;
            bool Asleep(int i) => ((asleep >> i) & 1) == 1;
            bool selectable = Ready(worker) && !Asleep(worker);
            int expected = 0;
            for (int i = 0; i < 4; i++)
                if (Ready(i) && (i < worker || Asleep(i))) expected += 1 << i;
            Check(WorkerRules.SuccessorCandidates(runnable, asleep, worker, true) ==
                (selectable ? expected : -1), "sleep set");
            Check(WorkerRules.SuccessorCandidates(runnable, asleep, worker, false) ==
                (selectable ? 0 : -1), "unreduced schedule");
            int candidates = WorkerDispatch.Candidates(runnable, asleep, worker, true);
            Check(candidates == (selectable ? expected : -1), "dispatch candidates");
            Check(WorkerDispatch.Candidates(runnable, asleep, worker, false) ==
                (selectable ? 0 : -1), "unreduced dispatch");
            if (!selectable) continue;

            // Vary which pending operations commute with this step.
            // A conflict wakes a previously sleeping worker too.
            for (int independent = 0; independent < 16; independent++)
            {
                int next = 0;
                for (int i = 0; i < 4; i++)
                    if (WorkerRules.ContainsWorker(candidates, i))
                        next = WorkerDispatch.Defer(next, i, (independent & (1 << i)) != 0, candidates);
                Check(next == (expected & independent), "deferred workers after a shared step");
            }
        }

        Check(WorkerRules.AcquireDepth(1, 1, 2) == 3 && WorkerRules.AcquireDepth(1, 0, 2) == -1, "reentrancy");
        Check(!MachineRules.MatchesCommand(0, 0, false, false, 0, 0), "absent payload");
        Check(MachineRules.MatchesCommand(0, 0, true, true, 0, 42), "command wildcard");
        // Watch for Allow(false) in every three-command history. The
        // other cases are Allow(true) and Block (no payload).
        for (int history = 0; history < 27; history++)
        {
            int[] commands = [history % 3, history / 3 % 3, history / 9];
            bool seen = false;
            foreach (int command in commands)
            {
                bool matches = MachineRules.MatchesCommand(0, command == 2 ? 1UL : 0UL,
                    false, command != 2, 0, command == 1 ? 1UL : 0UL);
                seen = MachineRules.SeenAfter(seen, true, matches);
            }
            Check(seen == Array.Exists(commands, command => command == 0), "observed false payload");
        }
        foreach (string answer in new[] { "sat", "unsat", "unknown", "", "timeout" })
        {
            int successor = HistoryChecks.Successor(answer);
            Check(successor == (answer switch { "sat" => 1, "unsat" => 0, _ => -1 }), "successor disposition");
            foreach (bool excluding in new[] { false, true })
            {
                Check(!HistoryChecks.ValidInitial(true, answer, excluding), "failed initialization query");
                Check(HistoryChecks.ValidInitial(false, answer, excluding) ==
                    (excluding ? successor == 0 : successor == 1), "unique initial state");
            }
        }
        Check(SolverProtocol.AfterTrial(0) == 0 && SolverProtocol.AfterTrial(251) == 101, "trial budget");
        Check(SolverProtocol.Coverage("unknown") == Reachability.Unknown, "unknown reachability");
        Check(SolverProtocol.Batch(1, 1, 1, true, true) == BatchResult.Reject, "unexpected solver output");
        Console.WriteLine("ok   self composed arithmetic, decoder, scheduler, history and solver rules");
    }
}
