sealed partial class Proof
{
    bool EnumState(Slot? slot) => slot is { Kind: 's', Type: { } type } && world.Enums.ContainsKey(type);

    IEnumerable<Val> StateValues(Slot slot) => world.EnumNames[slot.RequireType()].Keys
        .Select(k => ReadScalar(Smt.Const(k, slot.Bits), slot));

    // A CLR enum may carry any value of its underlying integer type.
    // A transition can stay at the seed, reach a named state, or produce
    // an unnamed value. Each exclusion must survive the induction step.
    List<Func<Val, Val, Cond>> EnumFacts(Slot slot, Val seed)
    {
        var values = StateValues(slot).ToArray();
        Cond Same(Val x) => _s.Compare("=", x, seed);
        var facts = new List<Func<Val, Val, Cond>>
        {
            (x, _) => Same(x),
            (x, _) => values.Aggregate(Same(x), (p, v) => _s.Or(p, _s.Compare("=", x, v)))
        };
        foreach (Val v in values)
            facts.Add((x, _) => _s.Or(Same(v), _s.Not(_s.Compare("=", x, v))));
        return facts;
    }

    // A lambda may forward to a named, static transition. Check the
    // complete body with the ordinary read-only selector rules. Do not
    // recursively admit arbitrary calls made by the transition itself.
    bool Transition(Callee c) => !c.HasThis && c.Def is { } fn
        && c.TypeArgs.Length == 0 && c.MethodArgs.Length == 0
        && c.Sig.ParameterTypes is [var state, var input] && c.Sig.ReturnType == state
        && world.Enums.ContainsKey(state) && world.Enums.ContainsKey(input)
        && SimpleSelector(fn, transition: true);

    const string OptimizedFunction = "Microsoft.FSharp.Core.OptimizedClosures/FSharpFunc`3";
    const string AdaptFolder = OptimizedFunction + "::Adapt(Microsoft.FSharp.Core.FSharpFunc`2<!0,Microsoft.FSharp.Core.FSharpFunc`2<!1,!2>>)"
        + OptimizedFunction + "<!0,!1,!2>";

    bool EnumFolderTypes(string[] types) => types is [var state, var input, var result]
        && state == result && world.Enums.ContainsKey(state) && world.Enums.ContainsKey(input);

    bool EnumFolderType(string type) => type.StartsWith(OptimizedFunction + "<", StringComparison.Ordinal)
        && EnumFolderTypes(World.SplitArgs(type[(OptimizedFunction.Length + 1)..^1]));

    static bool FolderInvoke(Callee c) => c.ReferencedAssembly == "FSharp.Core"
        && c.HasThis && c.Key == OptimizedFunction + "::Invoke(!0,!1)!2";

    // Optimized F# folds adapt a named function before entering the loop.
    // Adapt is the identity only for an already optimized closure. Check
    // the actual override again at invocation before running its body.
    bool EnumFolderCall(Callee c, string[] types, State st, Frame f, int pc, out bool dies)
    {
        dies = false;
        if (c.ReferencedAssembly != "FSharp.Core" || !EnumFolderTypes(types)) return false;
        string state = types[0], input = types[1];
        bool adapt = !c.HasThis && c.Key == AdaptFolder;
        if (!adapt && !FolderInvoke(c)) return false;
        Slot slot = SlotOf(state);
        var fn = st.Stack[adapt ? ^1 : ^3];
        var d = OptimizedFolder(fn, state, input);
        if (d == null || !SimpleSelector(d.Fn, slot))
            throw new Unsupported("fold requires a read-only accumulator function");
        if (adapt) return true;
        Val item = PopNumber(st), acc = PopNumber(st);
        PopNumber(st);
        Cond returned = Cond.False;
        Val value = acc;
        foreach (var ret in Run(d.Fn, DelegateArgs(d, acc, item), [], st.Path, st.Mem, checks: f.ChecksAt(pc)))
        {
            value = _s.Ite(ret.Path, StoreTo(ret.RequireValue(), slot), value);
            returned = _s.Or(returned, ret.Path);
        }
        st.Path = returned;
        if (returned.K == false) return dies = true;
        st.Stack.Add(value);
        return true;
    }
}
