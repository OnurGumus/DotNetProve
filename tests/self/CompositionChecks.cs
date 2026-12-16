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

    public static void Run()
    {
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
            Check(DecodeRules.SwitchEnd(5, count, length) == expected, "switch operand size");
            Check(DecodeRules.SwitchInstructionEnd(0, count, length) == expected, "switch length");
        }
        for (int operand = 0; operand <= 255; operand++)
        {
            int signed = unchecked((sbyte)operand);
            Check(DecodeRules.DirectTarget(128, operand, true, 256) == 128 + signed, "short branch");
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
        }

        Check(WorkerRules.AcquireDepth(1, 1, 2) == 3 && WorkerRules.AcquireDepth(1, 0, 2) == -1, "reentrancy");
        Check(!MachineRules.MatchesCommand(0, 0, false, false, 0, 0), "absent payload");
        Check(MachineRules.MatchesCommand(0, 0, true, true, 0, 42), "command wildcard");
        Check(SolverProtocol.AfterTrial(0) == 0 && SolverProtocol.AfterTrial(251) == 101, "trial budget");
        Check(SolverProtocol.Coverage("unknown") == Reachability.Unknown, "unknown reachability");
        Check(SolverProtocol.Batch(1, 1, 1, true, true) == BatchResult.Reject, "unexpected solver output");
        Console.WriteLine("ok   self composed arithmetic, decoder, scheduler, history and solver rules");
    }
}
