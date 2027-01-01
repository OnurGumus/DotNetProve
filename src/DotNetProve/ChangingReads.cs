sealed partial class Proof
{
    // A mutable static has one value per call. A clock or a generator
    // can give two different answers even within the same call.
    readonly Dictionary<string, int> _readCounts = new();
    readonly Dictionary<string, Cond> _readPaths = new();

    Val ReadInput(string source, string type, Cond path)
    {
        int n = _readCounts[source] = _readCounts.GetValueOrDefault(source) + 1;
        string label = $"{(_secondCall ? "second" : "first")} call {source}";
        string name = "rd_" + SmtName(n == 1 ? label : $"{label} #{n}");
        if (path.K != true) _readPaths.Add(name, path);
        return ScalarInput(name, SlotOf(type), utcClock: source is "DateTimeOffset.UtcNow" or "TimeProvider.GetUtcNow");
    }

    const string ProviderUtcNow = "System.TimeProvider::GetUtcNow()System.DateTimeOffset";

    // A known override is dispatched normally. For an unknown provider,
    // expose the assumption behind both proofs and counterexamples.
    Val ProviderRead(State st, Frame f, int pc)
    {
        if (_indices.Count != 0 || _mapping != 0 || _constructing != 0 || f.NoAlloc || f.NoOverflow)
            throw new Unsupported("TimeProvider.GetUtcNow in a repeated predicate, constructor or resource check");
        RuntimeContract(f, st, pc, "timeProvider", "TimeProvider.GetUtcNow contract",
            "GetUtcNow returns a UTC time normally without observable writes.");
        return ReadInput("TimeProvider.GetUtcNow", OffsetType, st.Path);
    }

    // An opaque non-null receiver. Only the exact value from the framework
    // getter can stand for Random.Shared, never an arbitrary Random subclass.
    static readonly Val SharedRandom = Smt.Mixed with { Null = Cond.False };

    bool ChangingRead(Callee call, State st, Frame f, int pc, bool virtualCall)
    {
        string? source = call.Key switch
        {
            "System.DateTime::get_Now()System.DateTime" => "DateTime.Now",
            "System.DateTime::get_UtcNow()System.DateTime" => "DateTime.UtcNow",
            "System.DateTimeOffset::get_Now()System.DateTimeOffset" => "DateTimeOffset.Now",
            "System.DateTimeOffset::get_UtcNow()System.DateTimeOffset" => "DateTimeOffset.UtcNow",
            "System.Environment::get_TickCount()Int32" => "Environment.TickCount",
            "System.Environment::get_TickCount64()Int64" => "Environment.TickCount64",
            "System.Guid::NewGuid()System.Guid" when FrameworkGuid() => "Guid.NewGuid",
            "System.Random::get_Shared()System.Random" => "Random.Shared",
            "System.Random::Next()Int32" or "System.Random::Next(Int32)Int32" or
                "System.Random::Next(Int32,Int32)Int32" => "Random.Shared.Next",
            _ => null
        };
        if (source == null || UsesZeroCore()) return false;
        bool next = source == "Random.Shared.Next";
        if (call.HasThis != next || virtualCall != next ||
            next && !ReferenceEquals(st.Stack[^(call.Sig.ParameterTypes.Length + 1)], SharedRandom)) return false;
        RequireFrameworkMember(call);
        string type = call.Sig.ReturnType;
        if (TimeRules.IsTimeType(type) && !FrameworkTime(type)) return false;
        // A single symbolic execution of a predicate may stand for many
        // invocations. One sampled value cannot represent all those reads.
        if (_indices.Count != 0 || _mapping != 0)
            throw new Unsupported($"[Deterministic] {source} inside a quantified predicate or mapping");
        if (_constructing != 0)
            throw new Unsupported($"[Deterministic] {source} during constructor replay");
        if (f.NoAlloc)
            throw new Unsupported($"[NoAlloc] cannot establish allocation behavior for {source}");

        if (next)
        {
            int count = call.Sig.ParameterTypes.Length;
            Val max = count > 0 ? PopNumber(st) : Smt.Const(int.MaxValue, 32);
            Val min = count == 2 ? PopNumber(st) : ZeroIndex;
            st.Stack.RemoveAt(st.Stack.Count - 1);
            var valid = _s.Compare("bvsle", min, max);
            var normal = _s.And(st.Path, valid);
            ExceptionCheck(st, valid, OutOfRange, "Random.Shared.Next has an invalid range", f, pc);
            // An unmatched catch can leave the failing path live for further
            // diagnostics. Invalid bounds never reach the generator.
            st.Path = normal;
            if (st.Path.K == false) return true;
            // A successful draw advances the thread's generator even if its
            // result is discarded. Its return value is still well-defined.
            CheckPurity(st, Cond.False, "advances Random.Shared state", f.Method, pc, f.Caller, blocksComparison: false);
            var draw = ReadInput(source, type, st.Path);
            // Equal endpoints return min. Guard the range by the normal
            // path so invalid bounds still have a throwing witness.
            var range = _s.And(_s.Compare("bvsle", min, draw),
                _s.Or(_s.Compare("bvslt", draw, max), _s.Compare("=", draw, min)));
            _s.Defs.Append($"(assert (=> {st.Path.Smt} {range.Smt}))\n");
            st.Stack.Add(draw);
        }
        else if (source == "Random.Shared")
            st.Stack.Add(SharedRandom);
        else
        {
            var value = ReadInput(source, type, st.Path);
            // TickCount wraps through negative Int32 values. TickCount64
            // represents elapsed milliseconds since boot.
            if (source == "Environment.TickCount64")
                _s.Defs.Append($"(assert (bvsge {value.Smt} (_ bv0 64)))\n");
            else if (type == "System.Guid")
            {
                // Version 4 and RFC 4122 variant in the CLR's little-endian
                // layout. This excludes Guid.Empty without assuming uniqueness.
                _s.Defs.Append($"(assert (= ((_ extract 63 60) {value.Smt}) #x4))\n");
                _s.Defs.Append($"(assert (= ((_ extract 71 70) {value.Smt}) #b10))\n");
            }
            st.Stack.Add(value);
        }
        return true;
    }
}
