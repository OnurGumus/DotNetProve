sealed partial class Proof
{
    const string OffsetType = "System.DateTimeOffset";
    const string OffsetCalendar = OffsetType + "::.ctor(Int32,Int32,Int32,Int32,Int32,Int32,System.TimeSpan)";
    const string OffsetFromTicks = OffsetType + "::.ctor(Int64,System.TimeSpan)";

    // UTC ticks still suffice for comparison, including F# structural
    // comparison. Carry the offset separately through scalar stores. If
    // packed storage loses it, allow every offset valid for these UTC ticks.
    readonly Dictionary<string, (Val Address, Val Offset)> _storedOffsets = new();
    readonly Dictionary<string, Val> _inputOffsets = new(), _secondOffsets = new();
    int _offsets;
    Val OffsetOf(Val date)
    {
        if (date.OffsetTicks is { } known) return known;
        RequireExactWitness("an unknown date offset");
        if (_indices.Count > 0 || _mapping != 0)
            throw new Unsupported("an unknown date offset inside a quantified predicate");
        return AnyOffset(date);
    }

    Val AnyOffset(Val utc)
    {
        // The CLR stores whole minutes between -14:00 and +14:00.
        // Decode invalid combinations as zero instead of constraining a
        // caller's path (a value may exist only on one branch).
        Val minutes = _s.Fresh($"offsetMinutes{_offsets++}", 12);
        Val ticks = _s.Binary("bvmul", _s.Resize(minutes, 64, true), Smt.Const(PerMinute, 64));
        Cond valid = _s.And(_s.Compare("bvule", _s.Binary("bvadd", minutes, Smt.Const(840, 12)), Smt.Const(1680, 12)),
            _s.Compare("bvule", _s.Binary("bvadd", utc, ticks), Smt.Const((ulong)DateTime.MaxValue.Ticks, 64)));
        return _s.Ite(valid, ticks, Smt.Const(0, 64));
    }

    static Val OffsetConstant(DateTimeOffset value) =>
        Smt.Const((ulong)value.UtcTicks, 64) with { OffsetTicks = Smt.Const((ulong)value.Offset.Ticks, 64) };

    static DateTimeOffset CalendarOffset(Val[] args)
    {
        if (args.Any(a => a.K == null))
            throw new Unsupported("a DateTimeOffset made from nonconstant components");
        int Part(int i) => (int)args[i].K!.Value;
        var offset = new TimeSpan((long)args[^1].K!.Value);
        return args.Length == 2 ? new DateTimeOffset((long)args[0].K!.Value, offset)
            : new DateTimeOffset(Part(0), Part(1), Part(2), Part(3), Part(4), Part(5), offset);
    }

    // Count full Gregorian cycles since 0001-01-01. The last leap day
    // of a cycle belongs to its last year, not to a new century/year.
    Val CalendarYear(Val local)
    {
        if (local.K is ulong k && k <= (ulong)DateTime.MaxValue.Ticks)
            return Smt.Const((ulong)new DateTime((long)k).Year, 32);
        Val days = _s.Resize(_s.Binary("bvudiv", local, Smt.Const(PerDay, 64)), 32, false);
        return CalendarPart(days, "get_Year");
    }

    Val CalendarPart(Val days, string part)
    {
        Val year = OneIndex;
        void Cycle(uint length, uint years, bool cap)
        {
            Val size = Smt.Const(length, 32);
            Val count = _s.Binary("bvudiv", days, size);
            if (cap)
                count = _s.Ite(_s.Compare("bvugt", count, Smt.Const(3, 32)), Smt.Const(3, 32), count);
            days = _s.Binary("bvsub", days, _s.Binary("bvmul", count, size));
            year = _s.Binary("bvadd", year, _s.Binary("bvmul", count, Smt.Const(years, 32)));
        }
        Cycle(146097, 400, false);
        Cycle(36524, 100, true);
        Cycle(1461, 4, false);
        Cycle(365, 1, true);
        if (part == "get_Year") return year;
        var leap = GregorianLeap(year);
        var month = OneIndex;
        var start = ZeroIndex;
        for (uint m = 2; m <= 12; m++)
        {
            var offset = MonthOffset(m, leap);
            var reached = _s.Compare("bvuge", days, offset);
            month = _s.Ite(reached, Smt.Const(m, 32), month);
            start = _s.Ite(reached, offset, start);
        }
        return part == "get_Month" ? month : _s.Binary("bvadd", OneIndex, _s.Binary("bvsub", days, start));
    }

    Cond GregorianLeap(Val year)
    {
        Cond Divides(uint divisor) => _s.Compare("=", _s.Binary("bvurem", year, Smt.Const(divisor, 32)), ZeroIndex);
        return _s.And(Divides(4), _s.Or(_s.Not(Divides(100)), Divides(400)));
    }

    // Month 13 is the start of the following year.
    Val MonthOffset(uint month, Cond leap)
    {
        uint days = month == 13 ? 365u : (uint)new DateOnly(1, (int)month, 1).DayNumber;
        var start = Smt.Const(days, 32);
        return month < 3 ? start : _s.Ite(leap, Smt.Const(days + 1, 32), start);
    }

    (Val Day, Cond Valid) GregorianDay(Val year, Val month, Val day)
    {
        var y = _s.Binary("bvsub", year, OneIndex);
        var leap = GregorianLeap(year);
        Val Div(uint n) => _s.Binary("bvudiv", y, Smt.Const(n, 32));
        var before = _s.Binary("bvadd", _s.Binary("bvmul", y, Smt.Const(365, 32)),
            _s.Binary("bvadd", _s.Binary("bvsub", Div(4), Div(100)), Div(400)));
        Val start = ZeroIndex, end = ZeroIndex;
        for (uint m = 1; m <= 12; m++)
        {
            var chosen = _s.Compare("=", month, Smt.Const(m, 32));
            start = _s.Ite(chosen, MonthOffset(m, leap), start);
            end = _s.Ite(chosen, MonthOffset(m + 1, leap), end);
        }
        var index = _s.Binary("bvsub", day, OneIndex);
        // An unknown month has an empty interval. Unsigned tests reject zero and negatives.
        var valid = _s.And(_s.Compare("bvult", y, Smt.Const(9999, 32)),
            _s.Compare("bvult", index, _s.Binary("bvsub", end, start)));
        return (_s.Binary("bvadd", before, _s.Binary("bvadd", start, index)), valid);
    }

    const string ParseOffset = OffsetType + "::TryParseExact(String,String,System.IFormatProvider,System.Globalization.DateTimeStyles,System.DateTimeOffset&)Boolean";
    const string ParseOffsets = OffsetType + "::TryParseExact(String,String[],System.IFormatProvider,System.Globalization.DateTimeStyles,System.DateTimeOffset&)Boolean";
    const string InvariantCulture = "System.Globalization.CultureInfo::get_InvariantCulture()System.Globalization.CultureInfo";
    // Only the exact framework getter can supply this opaque provider.
    static readonly Val InvariantProvider = Smt.Mixed with { Null = Cond.False };
    // Later parses of the same text must agree with these.
    sealed record OffsetFormat(string Patterns, System.Globalization.DateTimeStyles Styles)
    {
        public bool TryParse(string text, out DateTimeOffset value) =>
            DateTimeOffset.TryParseExact(text, Patterns.Split('|'), System.Globalization.CultureInfo.InvariantCulture, Styles, out value);
    }
    readonly List<(Val Input, OffsetFormat Format, Cond Path, Cond Success, Val Time)> _parses = [];

    string ParseFormat(Val format, Val styles, State st, bool multiple)
    {
        const ulong universal = (ulong)System.Globalization.DateTimeStyles.AssumeUniversal;
        const string seconds = "yyyy-MM-dd'T'HH:mm:ss";
        const string fraction = seconds + ".FFFFFFF";
        if (styles.K is not (0 or universal))
            throw new Unsupported("TryParseExact with styles other than None or AssumeUniversal");
        string Check(string? value) => value switch
        {
            seconds + "zzz" or fraction + "zzz" => value,
            seconds + "'Z'" or fraction + "'Z'" when styles.K == universal => value,
            _ => throw new Unsupported("TryParseExact outside the supported invariant offset formats")
        };
        if (!multiple) return Check(LiteralText(format));
        if (format.Strings is not { Region: >= 0, Length.K: > 0 and var length } array ||
            Smt.NullOf(format).K != false || !_literalSlots.TryGetValue(st.Mem[array.Region], out var literals) ||
            (ulong)literals.Count != length)
            throw new Unsupported("TryParseExact needs a nonempty array of literal formats");
        return string.Join("|", literals.OrderBy(p => p.Key).Select(p => Check(p.Value)));
    }

    bool ParseTime(Callee c, State st, Frame f, int pc)
    {
        if (c.Key is not (InvariantCulture or ParseOffset or ParseOffsets) || UsesZeroCore()) return false;
        if (c.Key == InvariantCulture)
        {
            RequireFrameworkMember(c);
            if (f.NoAlloc) throw new Unsupported("initialization of CultureInfo.InvariantCulture");
            st.Stack.Add(InvariantProvider);
            return true;
        }
        if (!FrameworkTime(OffsetType)) return false;
        RequireFrameworkMember(c);
        var address = PopNumber(st).Ref ?? throw new Unsupported("unknown TryParseExact result address");
        Val styles = PopNumber(st), provider = PopNumber(st), format = PopNumber(st), input = PopNumber(st);
        if (!ReferenceEquals(provider, InvariantProvider))
            throw new Unsupported("TryParseExact requires CultureInfo.InvariantCulture");
        var key = new OffsetFormat(ParseFormat(format, styles, st, c.Key == ParseOffsets),
            (System.Globalization.DateTimeStyles)styles.K!.Value);
        if (f.NoAlloc || _indices.Count > 0 || _mapping != 0 || _constructing != 0)
            throw new Unsupported("TryParseExact in an allocation check, predicate or constructor replay");
        RequireExactWitness("date parsing");
        Slot slot = SlotOf(OffsetType);
        var (success, time) = ParsedText(input, st, slot, key);
        Cond ok = _s.And(_s.Not(Smt.NullOf(input)), success);
        // Every valid result is possible on success. Failure clears the
        // caller's out parameter, including any previous nonzero offset.
        Val result = _s.Ite(ok, time, ZeroScalar(slot));
        Store(st, address, result, 8, f, pc, slot);
        st.Stack.Add(_s.FromCond(ok));
        return true;
    }

    // For fixed styles and formats, equal text must parse alike. It can come from
    // different objects, so compare contents wherever both calls run.
    (Cond Success, Val Time) ParsedText(Val input, State st, Slot slot, OffsetFormat key)
    {
        if (input.IsNullLiteral) return (Cond.False, ZeroScalar(slot));
        SpanV text = Text(input, "TryParseExact");
        bool SameSource(Val earlier) => Text(earlier, "TryParseExact") is var other &&
            StorageLayout.SameSpan(text.Mem == other.Mem, text.Start.Smt == other.Start.Smt, text.Length.Smt == other.Length.Smt);
        var known = _parses.Where(p => p.Format == key && SameSource(p.Input)).ToList();
        if (known.Any(p => p.Path.Smt == st.Path.Smt)) return (known[0].Success, known[0].Time);
        // Another branch may have parsed this string. Reuse its result, but
        // record this path too: facts said there do not hold here.
        int n = _parses.Count;
        Cond success;
        Val time;
        if (known.Count != 0)
            (success, time) = (known[0].Success, known[0].Time);
        else if (LiteralText(input) is { } literal)
        {
            // Literal framework results have exact bytes too. Keep the
            // entry below so equal symbolic inputs agree with this parse.
            bool parsed = key.TryParse(literal, out var value);
            success = parsed ? Cond.True : Cond.False;
            time = OffsetConstant(value);
        }
        else
        {
            (success, time) = (_s.FreshBool($"parsed{n}"), FreshScalar($"parsedUtc{n}", slot));
            // Every format accepted by ParseFormat requires at least the
            // 19 characters of yyyy-MM-ddTHH:mm:ss before the zone.
            _s.Defs.Append($"(assert (=> {success.Smt} (bvuge {text.Length.Smt} (_ bv19 32))))\n");
        }
        foreach (var earlier in _parses)
        {
            if (earlier.Format != key || earlier.Success.Smt == success.Smt) continue;
            Cond both = _s.And(_s.And(st.Path, earlier.Path), _s.And(_s.Not(Smt.NullOf(input)), _s.Not(Smt.NullOf(earlier.Input))));
            if (both.K == false) continue;
            Cond same = _s.And(both, SameText(Text(earlier.Input, "TryParseExact"), text, st.Mem, both, indexed: false));
            if (same.K == false) continue;
            _s.Defs.Append($"(assert (=> {same.Smt} (and (= {earlier.Success.Smt} {success.Smt}) (= {earlier.Time.Smt} {time.Smt}) " +
                $"(= {OffsetOf(earlier.Time).Smt} {OffsetOf(time).Smt}))))\n");
        }
        _parses.Add((input, key, st.Path, success, time));
        return (success, time);
    }
}
