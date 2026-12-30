using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed record CalendarParts(Val Year, Val Month, Val Day);

sealed partial class Proof
{
    // A struct getter reads through an address. Only reuse constructor
    // arguments for the exact write, including its memory version.
    readonly Dictionary<(string Version, string Address, int Bits), CalendarParts> _storedCalendars = new();

    // The scalar is the comparison key. DateTimeOffset also carries a local offset.
    // In particular DateTimeOffset.Ticks is *not* the represented value.
    const string DateOnlyType = "System.DateOnly";
    static bool TimeType(string? type) => type is DateOnlyType or "System.DateTimeOffset" or "System.DateTime" or "System.TimeSpan";

    bool FrameworkTime(string? type) => type != null && TimeType(type) && !UsesZeroCore() &&
        !world.AmbiguousStorage.Contains(type) &&
        world.Types.GetValueOrDefault(type) is { } def &&
        world.Types.GetValueOrDefault("System.Object") is { } core && core.M == def.M;

    // Only addresses consumed immediately by tick getters. No call can
    // reach these slots, even if its heap write set is unknown.
    readonly HashSet<int> _privateTickSlots = [];

    // An immediate call to a framework tick getter consumes the field or slot
    // address without writing through it or letting the address escape.
    static bool ReadsTicks(Module m, int field, BlobReader next) =>
        ReadsTicks(m, FieldTypeOf(m, field), next);

    static bool ReadsTicks(Module m, string? slotType, BlobReader next)
    {
        if (next.RemainingBytes < 5 || next.ReadByte() != (byte)ILOpCode.Call) return false;
        var token = MetadataTokens.EntityHandle(next.ReadInt32());
        if (token.Kind != HandleKind.MemberReference) return false;
        var member = m.R.GetMemberReference((MemberReferenceHandle)token);
        if (member.Parent.Kind != HandleKind.TypeReference) return false;
        string type = m.TypeName(member.Parent);
        return TimeType(type) && slotType == type &&
            m.R.StringComparer.Equals(member.Name, type == "System.DateTimeOffset" ? "get_UtcTicks" : "get_Ticks") &&
            FrameworkTypeReference(m, member.Parent, "System.Runtime") &&
            member.DecodeMethodSignature(new TypeText(m), null) is
                { Header.IsInstance: true, GenericParameterCount: 0, ParameterTypes.Length: 0, ReturnType: "Int64" };
    }

    void AssumeTicks(string bits, string? type)
    {
        if (type == DateOnlyType && FrameworkTime(type))
            _s.Defs.Append($"(assert (bvule {bits} (_ bv{DateOnly.MaxValue.DayNumber} 32)))\n");
        if (type is "System.DateTime" or "System.DateTimeOffset" && FrameworkTime(type))
            _s.Defs.Append($"(assert (bvule {bits} (_ bv{DateTime.MaxValue.Ticks} 64)))\n");
    }

    // The UTC ticks occupy eight logical bytes. Inline storage also
    // includes the offset and padding in the framework DateTimeOffset.
    int ScalarStorageBytes(Slot slot) =>
        slot.Type == "System.DateTimeOffset" && FrameworkTime(slot.Type) ? 16 : slot.Bits / 8;

    // Enforce the domain at every typed read, including packed and by-ref
    // rows. An index can be bound by a quantifier, so keep the range in
    // the term itself. Every valid tick value remains representable.
    Val DecodeDateTicks(Val raw)
    {
        var max = Smt.Const((ulong)DateTime.MaxValue.Ticks, 64);
        Val ticks = _s.Ite(_s.Compare("bvule", raw, max), raw, max);
        // DateTime.MaxValue.Ticks fits in 62 bits. Expose the two high
        // zeros after clamping so Z3 simplifies signed and unsigned division
        // of date ticks alike, even across repeated reads.
        return _s.Narrow(ticks, 62, false, 64);
    }

    Val CompareTicks(Val left, Val right) =>
        _s.Ite(_s.Compare("bvslt", left, right), Smt.Const(uint.MaxValue, 32),
            _s.FromCond(_s.Compare("bvsgt", left, right)));

    bool CompareTimeValues(Callee call, string[] args, State st, Frame frame, int pc)
    {
        if (args is not [var type] || call.HasThis || !FSharpMember(call)) return false;
        bool option = OpenName(type) == OptionType && type.EndsWith('>');
        if (!FrameworkTime(option ? FunctionalTypes(type)[0] : type)) return false;
        bool order = call.Key == "Microsoft.FSharp.Core.LanguagePrimitives/HashCompare::GenericComparisonIntrinsic(!!0,!!0)Int32`1";
        string? test = GenericComparison(call);
        if (!order && test == null) return false;
        var stack = st.Stack;
        Val a = stack[^2], b = stack[^1];
        stack.RemoveRange(stack.Count - 2, 2);
        // None sorts before every Some, including Some TimeSpan.MinValue.
        var zero = option ? Smt.Const(0, SlotOf(FunctionalTypes(type)[0]).Bits) : ZeroIndex;
        var cmp = option
            ? _s.Ite(Smt.NullOf(a), _s.Ite(Smt.NullOf(b), ZeroIndex, Smt.Const(uint.MaxValue, 32)),
                _s.Ite(Smt.NullOf(b), OneIndex, CompareTicks(a.Some ?? zero, b.Some ?? zero)))
            : CompareTicks(a, b);
        if (order) stack.Add(cmp);
        else
        {
            string edit = EditedOperator(frame, pc, "");
            var result = _s.Compare(edit == "" ? test! : TimeComparison(edit), cmp, ZeroIndex);
            stack.Add(_s.FromCond(edit == "op_Inequality" ? _s.Not(result) : result));
        }
        return true;
    }

    Val? TimeConstant(Module module, int token, string field)
    {
        int at = field.IndexOf("::", StringComparison.Ordinal);
        if (at < 0 || !FrameworkTime(field[..at])) return null;
        if (!FrameworkFieldReference(module, token, field[..at], field[(at + 2)..]))
            throw new Unsupported("unresolved time field " + field);
        return field switch
        {
            "System.DateTimeOffset::MinValue" => OffsetConstant(DateTimeOffset.MinValue),
            "System.DateTimeOffset::MaxValue" => OffsetConstant(DateTimeOffset.MaxValue),
            "System.TimeSpan::Zero" or "System.DateTime::MinValue" => Smt.Const(0, 64),
            "System.TimeSpan::MinValue" => Smt.Const(1UL << 63, 64),
            "System.TimeSpan::MaxValue" => Smt.Const(long.MaxValue, 64),
            "System.DateTime::MaxValue" => Smt.Const((ulong)DateTime.MaxValue.Ticks, 64),
            _ => throw new Unsupported("time field " + field)
        };
    }

    static string TimeComparison(string op) => op switch
    {
        "op_LessThan" => "bvslt",
        "op_LessThanOrEqual" => "bvsle",
        "op_GreaterThan" => "bvsgt",
        "op_GreaterThanOrEqual" => "bvsge",
        "Equals" or "op_Equality" or "op_Inequality" => "=",
        "Compare" or "CompareTo" => "compare",
        _ => throw new Unsupported("time operation " + op)
    };

    bool TimeCall(Callee call, State st, Frame frame, int pc)
    {
        if (!call.Key.StartsWith("System.Date", StringComparison.Ordinal) &&
            !call.Key.StartsWith("System.TimeSpan::", StringComparison.Ordinal)) return false;
        string key = Short(call.Key);
        int at = key.IndexOf("::", StringComparison.Ordinal);
        if (at < 0 || !FrameworkTime(key[..at])) return false;
        RequireFrameworkMember(call);
        string type = key[..at], op = key[(at + 2)..];
        var stack = st.Stack;
        Val Pop() { var v = stack[^1]; stack.RemoveAt(stack.Count - 1); return v; }
        Val Receiver()
        {
            var receiver = Pop();
            // Async state machines keep addressed temporaries in the worker's
            // local slots. Read the current value, including its UTC offset.
            if (receiver is { Smt: "async local", Held: { IsArg: false } local }
                && frame.LocalSlots[local.Index].Type == type && frame.LocalRegion[local.Index] < 0)
                return Use(st.Locals[local.Index]);
            var address = receiver.Ref ?? throw new Unsupported("unknown time receiver");
            return Load(st, address, SlotOf(type), frame, pc);
        }
        if (call.HasThis && call.Sig.ParameterTypes.Length == 0 &&
            op == (type == "System.DateTimeOffset" ? "get_UtcTicks" : "get_Ticks"))
        {
            stack.Add(Receiver() with { OffsetTicks = null, Calendar = null });
            return true;
        }
        if (TimeKey(call.Key))
        {
            var args = new Val[call.Sig.ParameterTypes.Length];
            for (int i = args.Length - 1; i >= 0; i--) args[i] = Pop();
            if (op == ".ctor")
            {
                // C# also constructs straight into a local.
                var made = Pop().Ref ?? throw new Unsupported("unknown time receiver");
                Store(st, made, TimeResult(call.Key, args, st, frame, pc), SlotOf(type).Bits / 8, frame, pc, SlotOf(type));
            }
            else
                stack.Add(TimeResult(call.Key, call.HasThis ? [Receiver(), .. args] : args, st, frame, pc));
            return true;
        }
        if (!(call.HasThis ? call.Sig.ParameterTypes is [var t] && t == type
            : call.Sig.ParameterTypes is [var a, var b] && a == type && b == type))
            throw new Unsupported("time operation " + key);
        op = EditedOperator(frame, pc, op);
        string comparison = TimeComparison(op);
        Val right = Pop(), left = call.HasThis ? Receiver() : Pop();
        if (comparison == "compare")
            stack.Add(CompareTicks(left, right));
        else
        {
            var result = _s.Compare(comparison, left, right);
            stack.Add(_s.FromCond(op == "op_Inequality" ? _s.Not(result) : result));
        }
        return true;
    }

    const long PerDay = TimeSpan.TicksPerDay, PerHour = TimeSpan.TicksPerHour, PerMinute = TimeSpan.TicksPerMinute,
        PerSecond = TimeSpan.TicksPerSecond, PerMillisecond = TimeSpan.TicksPerMillisecond;

    // DateTime.Kind passes through these operations unseen.
    static readonly HashSet<string> _timeKeys =
    [
        "System.TimeSpan::.ctor(Int64)", "System.TimeSpan::.ctor(Int32,Int32,Int32)", "System.TimeSpan::FromTicks(Int64)",
        "System.TimeSpan::op_Addition(System.TimeSpan,System.TimeSpan)", "System.TimeSpan::Add(System.TimeSpan)",
        "System.TimeSpan::op_Subtraction(System.TimeSpan,System.TimeSpan)", "System.TimeSpan::Subtract(System.TimeSpan)",
        "System.TimeSpan::op_UnaryNegation(System.TimeSpan)", "System.TimeSpan::Negate()", "System.TimeSpan::Duration()",
        "System.TimeSpan::FromDays(Double)", "System.TimeSpan::FromHours(Double)", "System.TimeSpan::FromMinutes(Double)",
        "System.TimeSpan::FromSeconds(Double)", "System.TimeSpan::FromMilliseconds(Double)",
        "System.TimeSpan::FromDays(Int32)", "System.TimeSpan::FromHours(Int32)", "System.TimeSpan::FromMinutes(Int64)",
        "System.TimeSpan::FromSeconds(Int64)", "System.TimeSpan::FromMilliseconds(Int64)",
        "System.TimeSpan::get_Days()", "System.TimeSpan::get_Hours()", "System.TimeSpan::get_Minutes()",
        "System.TimeSpan::get_Seconds()", "System.TimeSpan::get_Milliseconds()",
        "System.TimeSpan::get_TotalDays()", "System.TimeSpan::get_TotalHours()", "System.TimeSpan::get_TotalMinutes()",
        "System.TimeSpan::get_TotalSeconds()", "System.TimeSpan::get_TotalMilliseconds()",
        "System.DateTime::get_Year()", "System.DateTime::get_Month()", "System.DateTime::get_Day()",
        "System.DateOnly::.ctor(Int32,Int32,Int32)", "System.DateOnly::get_DayNumber()",
        "System.DateOnly::get_Year()", "System.DateOnly::get_Month()", "System.DateOnly::get_Day()",
        "System.DateTime::.ctor(Int64)", "System.DateTime::.ctor(Int32,Int32,Int32)",
        "System.DateTime::.ctor(Int32,Int32,Int32,Int32,Int32,Int32)",
        "System.DateTime::.ctor(Int32,Int32,Int32,Int32,Int32,Int32,System.DateTimeKind)",
        "System.DateTime::op_Addition(System.DateTime,System.TimeSpan)", "System.DateTime::Add(System.TimeSpan)",
        "System.DateTime::op_Subtraction(System.DateTime,System.TimeSpan)", "System.DateTime::Subtract(System.TimeSpan)",
        "System.DateTime::op_Subtraction(System.DateTime,System.DateTime)", "System.DateTime::Subtract(System.DateTime)",
        "System.DateTime::AddTicks(Int64)", "System.DateTime::AddDays(Double)", "System.DateTime::AddHours(Double)",
        "System.DateTime::AddMinutes(Double)", "System.DateTime::AddSeconds(Double)", "System.DateTime::AddMilliseconds(Double)",
        "System.DateTime::get_Date()", "System.DateTime::get_TimeOfDay()", "System.DateTime::get_DayOfWeek()",
        "System.DateTime::get_Hour()", "System.DateTime::get_Minute()", "System.DateTime::get_Second()", "System.DateTime::get_Millisecond()",
        OffsetCalendar, OffsetFromTicks,
        "System.DateTimeOffset::op_Addition(System.DateTimeOffset,System.TimeSpan)", "System.DateTimeOffset::Add(System.TimeSpan)",
        "System.DateTimeOffset::op_Subtraction(System.DateTimeOffset,System.TimeSpan)", "System.DateTimeOffset::Subtract(System.TimeSpan)",
        "System.DateTimeOffset::AddTicks(Int64)", "System.DateTimeOffset::AddDays(Double)", "System.DateTimeOffset::AddHours(Double)",
        "System.DateTimeOffset::AddMinutes(Double)", "System.DateTimeOffset::AddSeconds(Double)", "System.DateTimeOffset::AddMilliseconds(Double)",
        "System.DateTimeOffset::get_Year()", "System.DateTimeOffset::get_Ticks()", "System.DateTimeOffset::get_Offset()",
        "System.DateTimeOffset::op_Subtraction(System.DateTimeOffset,System.DateTimeOffset)",
        "System.DateTimeOffset::Subtract(System.DateTimeOffset)", "System.DateTimeOffset::get_UtcDateTime()"
    ];

    static bool TimeKey(string key) => _timeKeys.Contains(key[..(key.LastIndexOf(')') + 1)]);

    // A direct .ctor call writes through its receiver. Only newobj
    // guarantees that the storage belongs to the result alone.
    bool TimeExpression(Callee call, ILOpCode code) =>
        ModelledTime(call) && (code == ILOpCode.Newobj || MethodName(call.Key) != ".ctor");

    bool ModelledTime(Callee call) =>
        (call.Key.StartsWith("System.Date", StringComparison.Ordinal) || call.Key.StartsWith("System.TimeSpan::", StringComparison.Ordinal))
        && TimeKey(call.Key) && FrameworkTime(call.Key[..call.Key.IndexOf("::", StringComparison.Ordinal)]);

    static long CalendarDate(Val[] args)
    {
        int[] n = args.Select(a => (int)a.K!.Value).ToArray();
        return n.Length == 3 ? new DateTime(n[0], n[1], n[2]).Ticks
            : new DateTime(n[0], n[1], n[2], n[3], n[4], n[5], n.Length == 7 ? (DateTimeKind)n[6] : DateTimeKind.Unspecified).Ticks;
    }

    static long TicksPer(string op) =>
        op.EndsWith("Days", StringComparison.Ordinal) ? PerDay
        : op.EndsWith("Hours", StringComparison.Ordinal) || op.EndsWith("Hour", StringComparison.Ordinal) ? PerHour
        : op.EndsWith("Minutes", StringComparison.Ordinal) || op.EndsWith("Minute", StringComparison.Ordinal) ? PerMinute
        : op.EndsWith("Milliseconds", StringComparison.Ordinal) || op.EndsWith("Millisecond", StringComparison.Ordinal) ? PerMillisecond
        : PerSecond;

    const string OutOfRange = "System.ArgumentOutOfRangeException", Overflows = "System.OverflowException";

    Val TimeResult(string key, Val[] args, State st, Frame f, int pc)
    {
        int at = key.IndexOf("::", StringComparison.Ordinal);
        string type = key[..at], op = key[(at + 2)..key.IndexOf('(')];
        Val Long(long v) => Smt.Const((ulong)v, 64);
        Val Binary(string code, Val a, long b) => _s.Binary(code, a, Long(b));
        void Check(Cond ok, string what, string exception) => StringThrows(st, ok, what, f, pc, exception);

        // A date outside its years throws, also after the sum wraps around.
        Val Date(Val ticks)
        {
            Check(_s.Compare("bvule", ticks, Long(DateTime.MaxValue.Ticks)), "makes a date out of range", OutOfRange);
            return ticks;
        }
        Val Shift(Val utc)
        {
            if (type != OffsetType) return Date(utc);
            Val offset = OffsetOf(args[0]);
            Date(_s.Binary("bvadd", utc, offset));
            return Date(utc) with { OffsetTicks = offset };
        }
        // The sum leaves the range exactly when both operands have a sign
        // that the result doesn't.
        Val Sum(Val a, Val b, bool subtract)
        {
            Val sum = _s.Binary(subtract ? "bvsub" : "bvadd", a, b);
            Cond Negative(Val v) => _s.Compare("bvslt", v, Long(0));
            Cond differs = _s.Not(_s.Compare("=", _s.FromCond(Negative(a)), _s.FromCond(Negative(sum))));
            Cond alike = _s.Compare("=", _s.FromCond(Negative(a)), _s.FromCond(Negative(b)));
            Check(_s.Not(_s.And(subtract ? _s.Not(alike) : alike, differs)), "overflows a TimeSpan", Overflows);
            return sum;
        }
        // One part of a clock: how many whole units, within the next larger one.
        Val Part(Val ticks, long unit, long within, bool signed)
        {
            Val whole = Binary(signed ? "bvsdiv" : "bvudiv", ticks, unit);
            return _s.Resize(within == 0 ? whole : Binary(signed ? "bvsrem" : "bvurem", whole, within), 32, true);
        }

        switch (op)
        {
            case ".ctor" when type == OffsetType:
                try { return OffsetConstant(CalendarOffset(args)); }
                catch (ArgumentException e)
                {
                    Check(Cond.False, "makes a DateTimeOffset out of range", e.GetType().FullName!);
                    return OffsetConstant(default);
                }
            case ".ctor" when args.Length == 1:
                return type == "System.TimeSpan" ? args[0] : Date(args[0]);
            case ".ctor" when type == "System.TimeSpan":
            {
                Val seconds = _s.Binary("bvadd", _s.Binary("bvadd", Binary("bvmul", _s.Resize(args[0], 64, true), 3600),
                    Binary("bvmul", _s.Resize(args[1], 64, true), 60)), _s.Resize(args[2], 64, true));
                return Scaled(seconds, PerSecond);
            }
            case ".ctor":
            {
                if (args.Length == 3 && (type == DateOnlyType || args.Any(v => v.K == null)))
                {
                    var (day, valid) = GregorianDay(args[0], args[1], args[2]);
                    Check(valid, "makes a date out of range", OutOfRange);
                    var date = type == DateOnlyType ? day : Binary("bvmul", _s.Resize(day, 64, false), PerDay);
                    // A successful constructor preserves its components. Keep
                    // the numeric value for comparisons and date arithmetic.
                    return date with { Calendar = new(args[0], args[1], args[2]) };
                }
                if (!args.All(a => a.K is not null)) throw new Unsupported("a DateTime made from a calendar date that isn't constant");
                // Without a Kind of its own, an invalid one still throws.
                try { return Long(CalendarDate(args)); }
                catch (ArgumentOutOfRangeException) { Check(Cond.False, "makes a date out of range", OutOfRange); return Long(0); }
                catch (ArgumentException) { Check(Cond.False, "makes a date of an unknown kind", "System.ArgumentException"); return Long(0); }
            }
            case "FromTicks" or "get_UtcDateTime":
                return args[0] with { OffsetTicks = null };
            case "get_Offset":
                return OffsetOf(args[0]);
            case "get_DayNumber": return args[0] with { Calendar = null };
            case "get_Year" or "get_Month" or "get_Day" when type != OffsetType:
            {
                Val part;
                if (args[0].Calendar is { } known)
                    part = op == "get_Year" ? known.Year : op == "get_Month" ? known.Month : known.Day;
                else
                {
                    part = CalendarPart(type == DateOnlyType ? args[0] :
                        _s.Resize(Binary("bvudiv", args[0], PerDay), 32, false), op);
                    // Expose the calendar component's range without requiring a
                    // solver to expand every division in a bounds-only proof.
                    var max = Smt.Const(op == "get_Year" ? 9999u : op == "get_Month" ? 12u : 31u, 32);
                    st.Path = _s.And(st.Path, _s.And(_s.Compare("bvuge", part, OneIndex), _s.Compare("bvule", part, max)));
                }
                // The getter returns Int32 even if its input came from a uint.
                // ArithmeticViews ignores literals, so keep a known component
                // as a typed result when checking unchecked arithmetic.
                if (f.NoOverflow && part.K != null) part = _s.Name(part.Smt, 32);
                return new Val(part.Smt, 32, part.K) { View = IntegerView.Signed };
            }
            case "get_Ticks" or "get_Year":
                Val local = _s.Binary("bvadd", args[0], OffsetOf(args[0]));
                return op == "get_Year" ? CalendarYear(local) : local;
            case "op_Addition" or "Add" when type == "System.TimeSpan":
                return Sum(args[0], args[1], false);
            case "op_Subtraction" or "Subtract" when type == "System.TimeSpan":
                return Sum(args[0], args[1], true);
            case "op_UnaryNegation" or "Negate" or "Duration":
            {
                Check(_s.Not(_s.Compare("=", args[0], Long(long.MinValue))), "negates TimeSpan.MinValue", Overflows);
                Val negated = _s.Binary("bvsub", Long(0), args[0]);
                return op == "Duration" ? _s.Ite(_s.Compare("bvslt", args[0], Long(0)), negated, args[0]) : negated;
            }
            // Two dates never lie further apart than a TimeSpan can hold.
            case "op_Subtraction" or "Subtract" when key.Contains($"({type})") || key.Contains($"({type},{type})"):
                return _s.Binary("bvsub", args[0], args[1]);
            case "op_Subtraction" or "Subtract":
                return Shift(_s.Binary("bvsub", args[0], args[1]));
            case "op_Addition" or "Add" or "AddTicks":
                return Shift(_s.Binary("bvadd", args[0], args[1]));
            case "AddDays" or "AddHours" or "AddMinutes" or "AddSeconds" or "AddMilliseconds":
                return Shift(_s.Binary("bvadd", args[0], UnitTicks(args[1], TicksPer(op))));
            // Valid date ticks are nonnegative. Match the signed operations
            // emitted for Ticks / TicksPerDay and Ticks % TicksPerDay.
            case "get_Date":
                return _s.Binary("bvsub", args[0], Binary("bvsrem", args[0], PerDay));
            case "get_TimeOfDay":
                return Binary("bvsrem", args[0], PerDay);
            case "get_DayOfWeek":
                return _s.Resize(Binary("bvsrem", Binary("bvadd", Binary("bvsdiv", args[0], PerDay), 1), 7), 32, false);
            case "get_Days":
                return Part(args[0], PerDay, 0, true);
            case "get_Hours" or "get_Minutes" or "get_Seconds" or "get_Milliseconds"
                or "get_Hour" or "get_Minute" or "get_Second" or "get_Millisecond":
            {
                long unit = TicksPer(op);
                return Part(args[0], unit, unit == PerHour ? 24 : unit == PerMillisecond ? 1000 : 60, type == "System.TimeSpan");
            }
            case "get_TotalDays" or "get_TotalHours" or "get_TotalMinutes" or "get_TotalSeconds" or "get_TotalMilliseconds":
                return Total(args[0], TicksPer(op));
            default:
                return key.Contains("(Double)") ? Interval(args[0], TicksPer(op)) : Scaled(_s.Resize(args[0], 64, true), TicksPer(op));
        }

        Val Scaled(Val units, long per)
        {
            long most = long.MaxValue / per;
            Check(_s.And(_s.Compare("bvsle", Long(-most), units), _s.Compare("bvsle", units, Long(most))),
                "makes a TimeSpan out of range", OutOfRange);
            return Binary("bvmul", units, per);
        }

        static string Real(long value) => $"((_ to_fp 11 53) RNE {(value < 0 ? $"(- {-(System.Numerics.BigInteger)value}.0)" : value + ".0")})";
        // True of every double. Without it Z3 works through the rounding of a
        // product or quotient only to find its sign.
        void SameSign(string valid, string number, Val ticks)
        {
            if (_indices.Count == 0)
                _s.Defs.Append($"(assert (=> {valid} (and (=> (fp.geq {number} {Real(0)}) (bvsge {ticks.Smt} (_ bv0 64))) " +
                    $"(=> (fp.leq {number} {Real(0)}) (bvsle {ticks.Smt} (_ bv0 64))))))\n");
        }
        Val Whole(string fp) => _s.Name($"((_ fp.to_sbv 64) RTZ {fp})", 64);

        // TimeSpan.FromMinutes(double) and its like. A converted int needs
        // no rounding: its product with any of these units fits a double.
        Val Interval(Val value, long per)
        {
            Val limit = Long(long.MaxValue / per);
            if (value.K is ulong bits)
            {
                double x = BitConverter.UInt64BitsToDouble(bits), ticks = x * per;
                Check(double.IsNaN(x) ? Cond.False : Cond.True, "makes a TimeSpan from NaN", "System.ArgumentException");
                Check(Math.Abs(ticks) <= 9223372036854775808.0 ? Cond.True : Cond.False, "overflows a TimeSpan", Overflows);
                return Long(ticks >= 9223372036854775808.0 ? long.MaxValue : (long)ticks);
            }
            if (_convertedInts.TryGetValue(value.Smt, out Val? whole))
            {
                Val units = _s.Resize(whole, 64, true);
                Check(_s.And(_s.Compare("bvsle", _s.Binary("bvsub", Long(0), limit), units), _s.Compare("bvsle", units, limit)),
                    "overflows a TimeSpan", Overflows);
                return Binary("bvmul", units, per);
            }
            string number = FP(value);
            Check(_s.Name($"(not (fp.isNaN {number}))"), "makes a TimeSpan from NaN", "System.ArgumentException");
            string scaled = _s.Term("(_ FloatingPoint 11 53)", $"(fp.mul RNE {number} {Real(per)})");
            string end = $"(fp.neg {Real(long.MinValue)})";
            Cond held = _s.Name($"(fp.leq (fp.abs {scaled}) {end})");
            Check(held, "overflows a TimeSpan", Overflows);
            Val ticks2 = _s.Ite(_s.Name($"(fp.eq {scaled} {end})"), Long(long.MaxValue), Whole(scaled));
            SameSign(held.Smt, number, ticks2);
            return ticks2;
        }

        // The ticks DateTime.AddDays and its like add: the whole units, and
        // then the rest rounded on its own.
        Val UnitTicks(Val value, long per)
        {
            if (world.ByKey("System.DateTime::AddUnits(Double,Int64,Int64)System.DateTime") is null)
                throw new Unsupported($"DateTime.{op} before .NET 7, which rounds to milliseconds");
            const string Far = "adds more than a date can hold";
            long most = DateTime.MaxValue.Ticks / per;
            if (value.K is ulong bits)
            {
                double x = BitConverter.UInt64BitsToDouble(bits);
                if (double.IsNaN(x))
                    return SaturatingCasts ? Long(0) : throw new Unsupported($"DateTime.{op} of NaN before .NET 9");
                bool far = Math.Abs(x) > most;
                Check(far ? Cond.False : Cond.True, Far, OutOfRange);
                double units = far ? 0 : Math.Truncate(x);
                return Long(far ? 0 : (long)units * per + (long)((x - units) * per));
            }
            if (_convertedInts.TryGetValue(value.Smt, out Val? whole))
            {
                Val units = _s.Resize(whole, 64, true);
                Check(_s.And(_s.Compare("bvsle", Long(-most), units), _s.Compare("bvsle", units, Long(most))), Far, OutOfRange);
                return Binary("bvmul", units, per);
            }
            string number = FP(value);
            // NaN passes .NET's own range check. It adds nothing since .NET 9.
            // Before that the processor decides, so any amount is possible.
            Cond nan = _s.Name($"(fp.isNaN {number})");
            Cond near = _s.Name($"(fp.leq (fp.abs {number}) {Real(most)})");
            Check(_s.Or(nan, near), Far, OutOfRange);
            string units2 = _s.Term("(_ FloatingPoint 11 53)", $"(fp.roundToIntegral RTZ {number})");
            string rest = _s.Term("(_ FloatingPoint 11 53)", $"(fp.mul RNE (fp.sub RNE {number} {units2}) {Real(per)})");
            Val added = _s.Binary("bvadd", Binary("bvmul", Whole(units2), per), Whole(rest));
            SameSign(near.Smt, number, added);
            if (_indices.Count != 0) throw new Unsupported($"DateTime.{op} of a computed number inside a quantified predicate");
            return _s.Ite(nan, SaturatingCasts ? Long(0) : _s.Fresh($"nan_ticks{_nan++}", 64), added);
        }

        Val Total(Val ticks, long per)
        {
            const double Most = 922337203685477.0;
            if (ticks.K is ulong k)
            {
                double total = (long)k / (double)per;
                return FloatBits(BitConverter.DoubleToUInt64Bits(per == PerMillisecond ? Math.Clamp(total, -Most, Most) : total), 64);
            }
            Val divided = FloatArithmetic("bvsdiv", ToFloat(ticks, 64), FloatBits(BitConverter.DoubleToUInt64Bits(per), 64));
            // Zero only for no ticks at all.
            if (_indices.Count == 0)
                _s.Defs.Append($"(assert (and (= (fp.gt {FP(divided)} {Real(0)}) (bvsgt {ticks.Smt} (_ bv0 64))) " +
                    $"(= (fp.lt {FP(divided)} {Real(0)}) (bvslt {ticks.Smt} (_ bv0 64)))))\n");
            if (per != PerMillisecond) return divided;
            Val top = FloatBits(BitConverter.DoubleToUInt64Bits(Most), 64), bottom = FloatBits(BitConverter.DoubleToUInt64Bits(-Most), 64);
            return _s.Ite(FloatCompare("bvsgt", divided, top), top, _s.Ite(FloatCompare("bvslt", divided, bottom), bottom, divided))
                with { Number = NumberKind.Float };
        }
    }
}
