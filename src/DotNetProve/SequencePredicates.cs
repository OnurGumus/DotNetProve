using System.Text;

// A source carries the bounds of an F# range or the UTF-16 text of a
// StringRuneEnumerator. Integer ranges can also produce fresh enumerators.
sealed record PredicateSource(Val First, Val Last, Val Step, SpanV? Text = null);

sealed partial class Proof
{
    readonly HashSet<string> _runePredicates = [];
    const string RuneEnumerator = "System.Text.StringRuneEnumerator";
    const string IntSequence = "System.Collections.Generic.IEnumerable`1<Int32>";
    const string RuneSequence = "System.Collections.Generic.IEnumerable`1<System.Text.Rune>";
    const string RuneValue = "System.Text.Rune::get_Value()Int32";
    const string SeqModule = "Microsoft.FSharp.Collections.SeqModule::";
    const string SeqTest = "(Microsoft.FSharp.Core.FSharpFunc`2<!!0,Boolean>," + LinqSource + ")Boolean`1";

    bool SequenceCall(Callee c, string[] types, State st, Frame f, int pc)
    {
        var stack = st.Stack;
        if (c.Key == "System.String::EnumerateRunes()" + RuneEnumerator && !UsesZeroCore())
        {
            RequireFrameworkMember(c);
            var value = PopNumber(st);
            StringThrows(st, _s.Not(Smt.NullOf(value)), "calls EnumerateRunes of null", f, pc, "System.NullReferenceException");
            if (st.Path.K == false) return true;
            var text = Text(value, "EnumerateRunes");
            stack.Add(new Val("runes", 0, null) { Sequence = new(ZeroIndex, text.Length, OneIndex, text) });
            return true;
        }
        if (c.Key == RuneValue && !UsesZeroCore())
        {
            RequireFrameworkMember(c);
            var slot = SlotOf("System.Text.Rune");
            if (slot.Bits != 32) throw new Unsupported("unexpected Rune layout");
            stack.Add(DecodeRune(Load(st, PopNumber(st).Ref ?? throw new Unsupported("unknown Rune receiver"), slot, f, pc)));
            return true;
        }
        if (c.HasThis) return IteratorCall(c, st, f, pc);
        if (!FSharpMember(c)) return false;
        if (c.Key == "Microsoft.FSharp.Core.Operators/OperatorIntrinsics::RangeInt32(Int32,Int32,Int32)" + IntSequence)
        {
            Val last = PopNumber(st), step = PopNumber(st), first = PopNumber(st);
            NumericGuard(st, _s.NonZero(step), "an integer range with zero step", f, pc, "System.ArgumentException");
            if (st.Path.K == false) return true;
            if (Allocates(st, "creates an integer range", f, pc))
                st.Path = Cond.False;
            else
                stack.Add(new Val("range", 0, null) { Sequence = new(first, last, step) });
            return true;
        }
        if (types is not [var type] || stack.Count == 0 || stack[^1].Sequence is not { } source) return false;
        if (type != (source.Text == null ? "Int32" : "System.Text.Rune")) return false;
        if (c.Key == "Microsoft.FSharp.Core.Operators::CreateSequence(" + LinqSource + ")" + LinqSource + "`1")
            return true;
        if (c.Key is not (SeqModule + "ForAll" + SeqTest or SeqModule + "Exists" + SeqTest)) return false;
        PopNumber(st);
        Val fn = PopNumber(st);
        var d = new DelegateV(fn, FunctionTarget(fn, [type, "Boolean"]).RequireDefinition());
        if (CallbackBody(d.Fn) == CallbackEffect.Unknown)
            RequireReadOnlyPredicate(d.Fn, "a sequence predicate that writes memory");
        bool exists = MethodName(c.Key) == "Exists";
        if (BodyEdit(f.Method, pc) is { SwapQuantifier: true })
            exists = !exists;
        // Complementing a descending range preserves the scan order even
        // at Int32.MinValue. Unsigned distances cover the full 32-bit span.
        Cond descending = _s.Compare("bvslt", source.Step, ZeroIndex);
        Val Order(Val x) => descending.K == false ? x
            : _s.Ite(descending, _s.Binary("bvxor", x, Smt.Const(uint.MaxValue, 32)), x);
        Val lo = Order(source.First), hi = Order(source.Last);
        bool plain = _indices.Count == 0 && PlainScanText(source.Text);
        Cond result = Quantify(lo, hi, st, f, exists, true, (i, range) =>
        {
            Val item = Order(i);
            Cond selected = Cond.True;
            if (plain) item = Smt.Const('A', 32);
            else if (source.Text is { } text)
                (item, selected) = RuneAt(st, text, i);
            else if (source.Step.K is not (1 or uint.MaxValue))
            {
                Val stride = _s.Ite(descending, _s.Binary("bvsub", ZeroIndex, source.Step), source.Step);
                selected = _s.Compare("=", _s.Binary("bvurem", _s.Binary("bvsub", i, lo), stride), ZeroIndex);
            }
            Cond test = Predicate(d, item, _s.And(range, selected), st, f, pc);
            return exists ? test : _s.Or(_s.Not(selected), test);
        }, inclusive: source.Text == null);
        if (source.Text != null) _runePredicates.Add(result.Smt);
        stack.Add(_s.FromCond(result));
        return true;
    }

    // Only the witness trial can fix a string to repeated 'A'. Pin its
    // actual bytes for all aliases before folding a rune or indexed read.
    // Inside a predicate the whole string must predate the bound index.
    bool PlainScanText(SpanV? span)
    {
        if (_plainTextLimit is not int limit || span is not { Id: { } id, Start.K: 0 } ||
            _indices.Count != 0 && span.Mem >= _forAllRegions ||
            !_stringsOf.TryGetValue(id.Smt, out var original) || original.Span != span)
            return false;
        _s.Defs.Append($"(assert (bvule (str_len {id.Smt}) (_ bv{limit} 32)))\n");
        for (int i = 0; i < limit; i++)
            _s.Defs.Append($"(assert (= (str_byte {id.Smt} (_ bv{2 * i} 64)) #x41))\n")
                .Append($"(assert (= (str_byte {id.Smt} (_ bv{2 * i + 1} 64)) #x00))\n");
        return true;
    }

    bool FrameworkRune(string? type) => type == "System.Text.Rune" && !UsesZeroCore() &&
        world.Types.GetValueOrDefault(type) is { } def &&
        world.Types.GetValueOrDefault("System.Object") is { } core && core.M == def.M;

    // Every Rune constructor rejects surrogates and values past U+10FFFF.
    Cond ValidRune(Val bits) => _s.And(_s.Compare("bvult", bits, Smt.Const(0x110000, 32)),
        _s.Not(_s.Compare("bvult", _s.Binary("bvsub", bits, Smt.Const(0xd800, 32)), Smt.Const(0x800, 32))));

    void AssumeRune(Val bits)
    {
        // This can add definitions of its own, so finish it first.
        Cond valid = ValidRune(bits);
        _s.Defs.Append($"(assert {valid.Smt})\n");
    }

    // Arrays and unread storage can hold any bits. As for date ticks, keep
    // the domain in the term, since a quantifier can bind the index.
    Val DecodeRune(Val raw)
    {
        Cond valid = ValidRune(raw);
        return valid.K == true ? raw : _s.Ite(valid, raw, ZeroIndex);
    }

    // Input arrays and spans of Rune, including arrays held in fields. The
    // model has no arrays of structs that contain one.
    readonly HashSet<string> _runeInputs = new();

    // The proof reads invalid bits in an array as U+0000 (DecodeRune).
    // Report that value, since no Rune can hold the raw bits.
    static void ShowValidRunes(List<string> bytes)
    {
        for (int i = 0; i + 4 <= bytes.Count; i += 4)
            if (!bytes.GetRange(i, 4).Contains("??") &&
                !Rune.IsValid(Convert.ToInt32(bytes[i + 3] + bytes[i + 2] + bytes[i + 1] + bytes[i], 16)))
                for (int k = i; k < i + 4; k++) bytes[k] = "00";
    }

    (Val Unit, Val Next, Cond Pair, Cond Tail, Cond Surrogate) Utf16At(State st, SpanV text, Val i)
    {
        Val At(Val index) => _s.Resize(ElementOf(st, text, index), 32, false);
        Val Sub(Val x, uint n) => _s.Binary("bvsub", x, Smt.Const(n, 32));
        Cond Surrogate(Val x, uint start) => _s.Compare("bvult", Sub(x, start), Smt.Const(1024, 32));
        Val c = At(i), nextIndex = _s.Binary("bvadd", i, OneIndex), next = At(nextIndex);
        Cond high = Surrogate(c, 0xd800), low = Surrogate(c, 0xdc00);
        Cond tail = _s.And(low, _s.And(_s.NonZero(i), Surrogate(At(Sub(i, 1)), 0xd800)));
        Cond pair = _s.And(high, _s.And(_s.Compare("bvult", nextIndex, text.Length), Surrogate(next, 0xdc00)));
        return (c, next, pair, tail, _s.Or(high, low));
    }

    // Enumerate one scalar at each leading code unit. Lone surrogates
    // produce U+FFFD. A paired low surrogate never invokes the callback.
    (Val Value, Cond Selected) RuneAt(State st, SpanV text, Val i)
    {
        Val Sub(Val x, uint n) => _s.Binary("bvsub", x, Smt.Const(n, 32));
        var (c, next, pair, tail, surrogate) = Utf16At(st, text, i);
        Val scalar = _s.Binary("bvadd", _s.Binary("bvmul", Sub(c, 0xd800), Smt.Const(1024, 32)),
            _s.Binary("bvadd", Sub(next, 0xdc00), Smt.Const(0x10000, 32)));
        return (_s.Ite(pair, scalar, _s.Ite(surrogate, Smt.Const(0xfffd, 32), c)), _s.Not(tail));
    }
}
