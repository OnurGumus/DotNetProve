using System.Collections.Immutable;
using System.Reflection.Metadata;

sealed partial class Proof
{
    // A loop proof lives alongside a spec, never in the implementation.
    // Its arguments are observations. It cannot change the state we resume.
    sealed record LoopProof(MethodRef Method, Func<State, Val>[] Arguments, Dictionary<int, Instruction> Markers)
    {
        public bool HasFrame => Markers.Values.Any(x => x.Call == Modifies);
    }

    readonly Dictionary<string, Dictionary<int, MethodRef>> _loopProofs = new();
    Frame? _loopSpec;
    Val[] _observations = [];

    void ReadLoopProofs(Frame root, Val[] args)
    {
        _loopProofs.Clear();
        if (root.Method != _self) return;
        _loopSpec = root;
        _observations = args;
        var m = root.Method.M;
        var owner = m.R.GetMethodDefinition(root.Method.H).GetDeclaringType();
        foreach (var h in m.R.GetTypeDefinition(owner).GetMethods())
        {
            if (!m.Attribute(h, "LoopProofAttribute", out string? target)) continue;
            var parts = (target ?? "").Split('#');
            int index = 1;
            var call = world.Resolve(m, h);
            if (parts[0].Length == 0 || parts.Length > 2 ||
                parts.Length == 2 && (!int.TryParse(parts[1], out index) || index < 1) ||
                call.HasThis || call.Sig.ReturnType != "Int64" || call.Sig.GenericParameterCount != 0 || call.Def == null)
                throw new Unsupported("LoopProof requires a method name and a static Int64 measure");
            if (!_loopProofs.TryGetValue(parts[0], out var hints)) _loopProofs.Add(parts[0], hints = new());
            if (!hints.TryAdd(index, call.Def)) throw new Unsupported("duplicate LoopProof for " + target);
        }
    }

    LoopProof BindLoopProof(Frame f, int header, MethodRef hint)
    {
        var m = f.Method.M;
        var helper = CreateFrame(hint, [], ImmutableDictionary<int, string>.Empty);
        var code = Instructions(helper, true) ?? throw new Unsupported("unrecognized LoopProof");
        var markers = new Dictionary<int, Instruction>();
        int start = 0;
        foreach (var x in code)
        {
            if (x.Target >= 0 && x.Target <= x.Pc) throw new Unsupported("a back edge in a LoopProof");
            if (x.Call is LoopInvariant or Modifies)
            {
                if (code.Any(y => ControlFlow.CrossesAnnotation(y.Pc, y.Target, start, x.Pc)))
                    throw new Unsupported("a branch across a LoopProof annotation");
                markers.Add(x.Pc, x);
                start = x.End;
            }
            else if (!(x.Code == ILOpCode.Ret && x == code[^1]) && !x.StoresLocal &&
                !(x.Code == ILOpCode.Stfld && ClosureModelled(FieldOwner(FieldName(m, x.Operand)))) &&
                !ReadOnlyLoopExpression(m, x) && !(x.Code == ILOpCode.Call && ReadOnlyArrayScan(m, x)))
                throw new Unsupported($"LoopProof must be read-only ({x.Call ?? x.Code.ToString()} at IL_{x.Pc:x4})");
        }
        if (!markers.Values.Any(x => x.Call == LoopInvariant) || AddressTaken(helper.Il).Count != 0)
            throw new Unsupported("a LoopProof needs an invariant and cannot use addresses");

        List<string> Names(Frame frame)
        {
            var names = ParameterNames(m, m.R.GetMethodDefinition(frame.Method.H));
            if ((m.R.GetMethodDefinition(frame.Method.H).Attributes & System.Reflection.MethodAttributes.Static) == 0)
                names.Insert(0, "receiver");
            if (names.Count != frame.ArgSlots.Length) throw new Unsupported("missing parameter names in LoopProof");
            return names;
        }
        var inputs = Names(f);
        var spec = _loopSpec!;
        var observers = Names(spec);
        m.SourceAt(f.Method.H, header);
        var locals = Enumerable.Range(0, f.LocalSlots.Length).Select(i => m.LocalName(f.Method.H, header, i)).ToList();
        Func<State, Val> Bind(string name, int parameter)
        {
            var expected = helper.ArgSlots[parameter];
            void Match(Slot slot, int region)
            {
                if (slot != expected || region >= 0)
                    throw new Unsupported($"incompatible LoopProof parameter {name} ({slot.Type}, expected {expected.Type})");
            }
            int arg = inputs.IndexOf(name);
            if (arg >= 0)
            {
                Match(f.ArgSlots[arg], f.ArgRegion[arg]);
                return st => st.Args[arg];
            }
            int local = locals.IndexOf(name);
            if (local >= 0 && local == locals.LastIndexOf(name))
            {
                Match(f.LocalSlots[local], f.LocalRegion[local]);
                return st => st.Locals[local];
            }
            int input = observers.IndexOf(name);
            if (local < 0 && input >= 0)
            {
                Match(spec.ArgSlots[input], spec.ArgRegion[input]);
                return _ => _observations[input];
            }
            throw new Unsupported($"cannot bind LoopProof parameter {name} in {f.Method.Key} (locals: {string.Join(", ", locals)})");
        }
        return new(hint, Names(helper).Select(Bind).ToArray(), markers);
    }

    List<Return> EvaluateLoopProof(LoopProof proof, State head, string? check, WriteFrame? writes)
    {
        var f = CreateFrame(proof.Method, [], head.Mem, checks: BodyChecks.NoThrow | BodyChecks.NoOverflow);
        Interpreted.Add(proof.Method);
        var pending = new SortedDictionary<int, List<State>>();
        var results = new List<Return>();
        void Add(State st)
        {
            if (st.Path.K == false) return;
            if (!pending.TryGetValue(st.Pc, out var list)) pending.Add(st.Pc, list = new());
            list.Add(st);
        }
        Add(new State { Args = proof.Arguments.Select(get => get(head)).ToArray(), Locals = InitialLocals(f),
            Stack = new(), Mem = head.Mem, Path = head.Path });
        while (pending.Count != 0)
        {
            _solver.Budget.ThrowIfCancellationRequested();
            var (pc, states) = pending.First();
            pending.Remove(pc);
            var paths = states.Where(st => st.Resolved).ToList();
            foreach (var group in states.Where(st => !st.Resolved).GroupBy(MergeKey))
                paths.Add(Merge(group.ToList()));
            foreach (var st in paths)
            {
                if (!proof.Markers.TryGetValue(pc, out var marker))
                {
                    Step(f.Method.M, f, st, Add, results);
                    continue;
                }
                if (marker.Call == LoopInvariant)
                {
                    if (st.Stack.Count != 1) throw new Unsupported("invalid LoopProof invariant");
                    var fact = _s.NonZero(st.Stack[0]);
                    if (check != null) Oblige(st, fact, check, f.Method, pc);
                    st.Path = _s.And(st.Path, fact);
                }
                else if (writes != null) DeclareSegment(writes, st, f, pc);
                st.Stack.Clear();
                st.Pc = marker.End;
                Add(st);
            }
        }
        return results;
    }
}
