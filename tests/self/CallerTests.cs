using System;
using System.Collections.Immutable;
using System.Buffers.Binary;
using System.Numerics;
using System.Reflection.Metadata;
using Slot = DotNetProve.Core.Worker<string, string>;

// Exercise the production call chains with contracts erased. Derive the
// expected answers independently of IL decoding and the solver.
static class CallerTests
{
    static void Check(bool ok, string area)
    {
        if (!ok) throw new Exception($"Unexpected {area}");
    }

    public static void Run()
    {
        ProofPolicy();
        AsyncPhases();
        WorkerResults();

        // Exercise the same comparison with both assemblies' contracts erased.
        for (int flags = 0; flags < 128; flags++)
        {
            bool Bit(int bit) => (flags & (1 << bit)) != 0;
            Check(CallerProofs.StatusPrecedence(Bit(0), Bit(1), Bit(2), Bit(3), Bit(4), Bit(5), Bit(6)),
                $"report status for flags {flags}");
        }

        // Get the overloads from the runtime, including the floating-point
        // and smaller signed overloads that cannot use this integer model.
        foreach (var method in typeof(Math).GetMethods())
        {
            if (method.Name != nameof(Math.Abs)) continue;
            var operand = method.GetParameters()[0].ParameterType;
            static string TypeName(Type type) => type.IsPrimitive ? type.Name : type.FullName!;
            string key = $"System.Math::Abs({TypeName(operand)}){TypeName(method.ReturnType)}";
            bool modeled = operand == typeof(int) || operand == typeof(long);
            Check(ScalarLayout.AbsoluteInteger(key, method.Module.Assembly.GetName().Name!) == modeled, key);
            Check(!ScalarLayout.AbsoluteInteger(key, "Application"), "non-framework " + key);
        }

        // Combine evidence from both paths even if the stored number is
        // the same. Unknown contributes no evidence until arithmetic.
        foreach (IntegerView left in Enum.GetValues<IntegerView>())
        foreach (IntegerView right in Enum.GetValues<IntegerView>())
        {
            bool signed = left.HasFlag(IntegerView.Signed) || right.HasFlag(IntegerView.Signed);
            bool unsigned = left.HasFlag(IntegerView.Unsigned) || right.HasFlag(IntegerView.Unsigned);
            var expected = signed ? (unsigned ? IntegerView.Both : IntegerView.Signed) :
                unsigned ? IntegerView.Unsigned : IntegerView.Unknown;
            Check(SymbolicRules.JoinViews(left, right) == expected, "signedness after a branch");
        }

        foreach (int width in new[] { 16, 32, 64 })
        {
            int bytes = width / 8;
            Check(StorageLayout.ReferenceBytes(width) == bytes, "reference stride");
            Check(StorageLayout.SequenceStride(width, 't', sizeof(int)) == bytes, "string reference stride");
            foreach (int size in new[] { 1, 2, 4, 8, 16 })
            {
                int row = StorageLayout.RowBytes(size, false);
                Check(StorageLayout.SequenceStride(width, 'r', row) == bytes, "class reference stride");
                Check(StorageLayout.SequenceStride(width, 's', size) == size, "inline value stride");
            }
            Check(ScalarLayout.Size("IntPtr", false, false, width) == bytes, "native stride");
            Check(ScalarLayout.Size("Double", false, false, width) == sizeof(double), "double stride");
            Check(ScalarLayout.Size("Decimal", true, false, width) == sizeof(decimal), "decimal stride");
            Check(ScalarLayout.LoadWidth((int)ILOpCode.Ldind_i, width) == width, "native load");
            Check(ScalarLayout.LoadWidth((int)ILOpCode.Ldelem_u2, width) == 32, "ushort promotion");
            Check(WordOperations.WrapOffset(ulong.MaxValue, width) == (BigInteger.One << width) - 1, "offset wrap");
            // Compute the new address in unbounded arithmetic. Include
            // negative deltas and carries across the host word boundary.
            BigInteger modulus = BigInteger.One << width;
            foreach (ulong address in new[] { 0UL, 1UL, (ulong)(modulus - 1), ulong.MaxValue })
            foreach (long delta in new[] { long.MinValue, -1L, 0L, 1L, long.MaxValue })
            {
                ulong sum = WordOperations.AddOrSubtract(address, unchecked((ulong)delta), false);
                BigInteger expected = ((BigInteger)address + delta) & (modulus - 1);
                Check(WordOperations.WrapOffset(sum, width) == expected, "native address addition");
            }
            foreach (bool zero in new[] { false, true })
            foreach (int stride in new[] { 1, 2, 3, 4, 8, 16, int.MaxValue })
            {
                BigInteger available = (BigInteger.One << width) - 1 - (width == 32 && !zero ? 12 : 0);
                ulong limit = StorageLayout.ArrayLimit(width, zero, int.MaxValue, stride);
                Check(limit == BigInteger.Min(int.MaxValue, available / stride), "allocation bound");
                foreach (ulong maximum in new ulong[] { 0, 1, 2, 100, (ulong)Array.MaxLength, int.MaxValue })
                {
                    ulong last = StorageLayout.InputGrowthLimit(width, zero, stride, maximum);
                    // Account for both headers and both buffers in bytes, without
                    // using the production division or its closed-form solution.
                    bool Fits(BigInteger n) => 24 + (n + BigInteger.Min(2 * n, maximum)) * stride <= uint.MaxValue;
                    if (width == 32 && !zero)
                    {
                        Check(last <= maximum && Fits(last), "growth fits");
                        Check(last == maximum || !Fits(last + 1), "last growth count");
                    }
                    else Check(last == maximum, "no extra growth bound");
                }
            }
        }
        // A swapped writer and reader could still pass a round trip.
        Span<byte> unit = stackalloc byte[sizeof(char)];
        for (int i = 0; i <= ushort.MaxValue; ++i)
        {
            char c = (char)i;
            BinaryPrimitives.WriteUInt16LittleEndian(unit, c);
            Check(TextMemory.Octet(c, false) == unit[0] && TextMemory.Octet(c, true) == unit[1], "UTF-16 write");
            Check(TextMemory.Decode(unit[0], unit[1]) == c, "UTF-16 read");
        }
        Check(TextMemory.Offset(int.MaxValue, true) == uint.MaxValue, "last UTF-16 byte");
        Check(!BlockRules.Window(int.MaxValue - 1, int.MaxValue, 3), "instruction window overflow");
        Check(BlockRules.Window(int.MaxValue - 3, int.MaxValue, 3), "last instruction window");
        Check(StorageLayout.RowBytes(int.MaxValue / 8, false) == -1, "row presence byte");

        for (int a = -128; a <= 127; a++)
        for (int b = -128; b <= 127; b++)
        {
            ulong x = unchecked((byte)a), y = unchecked((byte)b);
            Check(WordOperations.Compare("bvsge", x, y, 8) == (a >= b), "signed comparison");
            Check(WordOperations.Compare("bvult", x, y, 8) == (x < y), "unsigned comparison");
            if (b == 0 || a == -128 && b == -1) continue;
            Check(unchecked((long)WordOperations.DivideWords(x, y, 8, false)) == a / b, "signed division");
            Check(unchecked((long)WordOperations.DivideWords(x, y, 8, true)) == a % b, "signed remainder");
        }
        for (int bits = 1; bits <= 64; bits++)
        {
            ulong sign = 1UL << (bits - 1);
            Check(QueryRules.Magnitude(sign, bits) == sign, "minimum signed magnitude");
            Check(QueryRules.Magnitude(ulong.MaxValue, bits) == 1, "sign-extended minus one");
            foreach (int bound in new[] { 0, 1, 2, int.MaxValue })
                Check(QueryRules.NegativeBound(bound, bits) == (ulong)(-new BigInteger(bound) & ((BigInteger.One << bits) - 1)),
                    "negative witness bound");
        }
        Check(!EvidenceRules.SimpleWord(false, true, 0), "zero-width witness");
        Check(!SuggestionRules.ValidDomain("unknown", "unsat"), "missing witness");
        Check(!SuggestionRules.ValidDomain("sat", "unknown"), "unresolved obligation");
        Check(SuggestionRules.NeedsHints(false, 1, 2, false, false, false), "partial width coverage");
        Check(!SuggestionRules.NeedsHints(false, 2, 2, false, false, false), "complete width coverage");
        Check(ScheduleSteps.AtomicIndex("CompareExchange", 3, 2) == -1, "missing comparand");
        for (int owner = -1; owner < 4; owner++)
        for (int worker = 0; worker < 4; worker++)
        {
            int depth = owner == -1 ? 0 : 2;
            int enter = ScheduleSteps.MonitorDepth(owner, worker, depth, true);
            Check(enter == (owner == -1 ? 1 : owner == worker ? 3 : -1), "monitor enter");
            int exit = ScheduleSteps.MonitorDepth(owner, worker, depth, false);
            Check(exit == (owner == worker ? 1 : -1), "monitor exit");
        }
        Console.WriteLine("ok   storage, UTF-16, division, discovery, witnesses and monitor callers");
    }

    static void WorkerResults()
    {
        // Finish slots in reverse order. Every slot can still be active,
        // have returned void, or have returned a distinct tuple element.
        for (int count = 2; count <= 4; count++)
        for (int mask = 0; mask < (int)Math.Pow(3, count); mask++)
        {
            var start = Enumerable.Range(0, count).Select(i => Slot.Start($"frame{i}")).ToImmutableArray();
            var workers = start;
            bool finished = true, hasTuple = true;
            int digits = mask;
            for (int i = count - 1; i >= 0; i--, digits /= 3)
            {
                int state = digits % 3;
                finished &= state != 0;
                hasTuple &= state == 2;
                if (state != 0) workers = workers.SetItem(i, Slot.Finish(state == 2 ? $"value{i}" : null));
                Check(start[i].RequireActive() == $"frame{i}" && start[i].Result == null, "saved worker");
                Check(workers[i].Active == (state == 0 ? $"frame{i}" : null), "active worker");
                Check(workers[i].Result == (state == 2 ? $"value{i}" : null), "finished worker result");
            }
            Check(Workers.AllFinished(workers) == finished, "worker completion");
            var results = Workers.TryCollectResults(workers);
            Check(results.HasValue == hasTuple, "complete tuple");
            if (hasTuple)
                Check(results.Value.SequenceEqual(Enumerable.Range(0, count).Select(i => $"value{i}")), "delegate order");
        }
    }

    static void AsyncPhases()
    {
        AsyncPhase<string> running = default;
        var yielding = running.TrySuspend(true).Value;
        var resuming = yielding.TryReturnFromYield(concurrent: true).Value;
        var completed = running.TryComplete(true, "result").Value;
        var phases = new[] { running, yielding, resuming, completed };
        Check(phases.Distinct().Count() == 4, "schedule distinguishes async phases");
        Check(!completed.Equals(running.TryComplete(true, "other").Value), "schedule distinguishes task results");

        // Exercise every operation on every phase, including calls between
        // MoveNext returning and the scheduler recording the resume.
        foreach (var phase in phases)
        {
            bool active = phase.Equals(running);
            Check(phase.CanRun == active && phase.NeedsResume == phase.Equals(resuming), "async dispatch");
            Check(phase.Result == (phase.Equals(completed) ? "result" : null), "task result lifetime");
            Check(phase.TrySuspend(true).HasValue == active && phase.TryComplete(true, "x").HasValue == active,
                "builder only runs during execution");
            Check(!phase.TrySuspend(false).HasValue && !phase.TryComplete(false, "x").HasValue &&
                !phase.TryComplete(true, null).HasValue, "invalid builder or missing result");
            Check(Nullable.Equals(phase.TryReturnFromYield(concurrent: true), phase.Equals(yielding) ? resuming : null),
                "concurrent yield queues a resume");
            Check(Nullable.Equals(phase.TryReturnFromYield(concurrent: false), phase.Equals(yielding) ? running : null),
                "ordinary yield resumes inline");
            Check(Nullable.Equals(phase.TryResume(), phase.Equals(resuming) ? running : null), "resume exactly once");
        }
    }

    static void ProofPolicy()
    {
        for (int mask = 0; mask < 16; mask++)
        {
            bool refuted = (mask & 1) != 0, dependency = (mask & 2) != 0;
            bool reason = (mask & 4) != 0, unknown = (mask & 8) != 0;
            Check(ProofRules.ExpectedFailure(refuted, reason, dependency, unknown) ==
                (!unknown && (refuted || dependency && reason)), "overlapping failure evidence");
            Check(ProofRules.CanInfer(true, "unknown", refuted, unknown) == (refuted && !unknown),
                "inference from a refutation");
        }

        foreach (var flags in new[] { BodyChecks.NoAlloc, BodyChecks.NoOverflow, BodyChecks.NoAlloc | BodyChecks.NoOverflow,
                     BodyChecks.NoThrow | BodyChecks.TypedThrows, (BodyChecks)int.MinValue })
        {
            var entry = ProofRules.ChecksAt(flags, 9, 10);
            Check(entry == (flags | BodyChecks.Preconditions), "call in the last entry instruction");
            Check(ProofRules.ChecksAt(entry, 20, 0) == entry, "nested call inside a precondition");
            Check(ProofRules.ChecksAt(flags, 10, 10) == flags, "call in the first body instruction");
        }

        foreach (int depth in new[] { 0, 1, int.MaxValue })
        {
            Check(ProofRules.Obligation(true, false, depth) == ObligationAction.Discard, "known obligation");
            Check(ProofRules.Obligation(false, true, depth) == ObligationAction.Discard, "unreachable obligation");
            var pending = depth == 0 ? ObligationAction.Record : ObligationAction.Doubt;
            Check(ProofRules.Obligation(false, false, depth) == pending, "live obligation");
        }

        // Enumerate concrete entry values. A redundant guard keeps a
        // nonempty set unchanged, including when just one value remains.
        for (int inputs = 0; inputs < 16; inputs++)
        for (int guard = 0; guard < 16; guard++)
        {
            var reject = SolverProtocol.Coverage((inputs & ~guard) == 0 ? "unsat" : "sat");
            var accept = SolverProtocol.Coverage((inputs & guard) == 0 ? "unsat" : "sat");
            bool unchanged = inputs != 0 && (inputs & guard) == inputs;
            Check(ProofRules.Redundant(reject, accept) == unchanged, "redundant precondition");
            Check(!ProofRules.Redundant(reject, Reachability.Unknown), "unknown accepted inputs");
            Check(!ProofRules.Redundant(Reachability.Unknown, accept), "unknown rejected inputs");
        }

        // The guard must keep the combined domain even if only one alias
        // arrangement has an input. Unknown rejections prevent a warning.
        string[] answers = ["sat", "unsat", "unknown"];
        foreach (string a in answers)
        foreach (string b in answers)
        foreach (string c in answers)
        foreach (string d in answers)
        {
            var reject = InputCases.Union(SolverProtocol.Coverage(a), SolverProtocol.Coverage(b));
            var accept = InputCases.Union(SolverProtocol.Coverage(c), SolverProtocol.Coverage(d));
            bool unchanged = a == "unsat" && b == "unsat" && (c == "sat" || d == "sat");
            Check(ProofRules.Redundant(reject, accept) == unchanged, "alias guard");
        }

        for (int bits = 1; bits <= 64; bits++)
        {
            BigInteger max = (BigInteger.One << bits) - 1;
            int wide = OverflowMath.ExactArithmeticWidth(bits);
            Check((max * max).GetBitLength() <= wide, "full unsigned product");
            BigInteger min = -(BigInteger.One << (bits - 1));
            Check((min * min).GetBitLength() + 1 == wide, "signed product including the sign bit");
        }
    }
}
