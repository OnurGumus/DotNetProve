using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string FrameMarker = "Prove::FrameStep(String,Int32,String,Int32,Char,String,Int32,Char,Char)" + TextReferencePair + "`1";

    // A visibly pushdown fold starts at ("",0). On a call it saves the
    // current state. On a return it consumes exactly the most recent save.
    // Check the driver on all three token classes, then inline the actual
    // transition into the caller's symbolic proof, including safety checks.
    Callee FrameTransition(Module m, Callee marker, List<Val> stack)
    {
        Unsupported Bad() => new("expected a balanced frame fold with one transition per input character");
        if (marker.MethodArgs is not [var type] || !world.Types.TryGetValue(type, out var d) ||
            d is not var (owner, handle) || owner != m ||
            stack[^4].Span is not { } literal || !_texts.TryGetValue(literal.Mem, out var name) ||
            !_strings.TryGetValue(name, out var original) || original != stack[^4] ||
            stack[^3].K is not ulong max || max == 0 || max > StorageLimits.GrowthCount(8, MaxArrayLength) ||
            max > int.MaxValue || stack[^2].K is not ulong open || stack[^1].K is not ulong close ||
            open == close || open > char.MaxValue || close > char.MaxValue) throw Bad();
        stack.RemoveRange(stack.Count - 4, 4);
        var def = m.R.GetTypeDefinition(handle);
        if (def.GetGenericParameters().Count != 0 ||
            def.GetMethods().Where(h => m.R.GetString(m.R.GetMethodDefinition(h).Name) == name).ToArray() is not [var id] ||
            world.Resolve(m, id) is not
            {
                Def: { } fn, HasThis: true,
                Sig.ParameterTypes: ["String"], Sig.ReturnType: "String"
            } driver || !FoldMethod(driver) || Contracts(fn).Has)
            throw Bad();
        Interpreted.Add(fn);
        var code = NodeBody(fn);
        const string Pair = "System.Tuple`2";
        int i = 0;
        Instruction Take() => i < code.Count ? code[i++] : throw Bad();
        Instruction Op(ILOpCode op) { var x = Take(); return x.Code == op ? x : throw Bad(); }
        int Store() => Take() is { StoresLocal: true } x ? x.Local : throw Bad();
        void Load(int slot) { if (Take() is not { LoadsLocal: true } x || x.Local != slot) throw Bad(); }
        void Number(int n) { if (IntLiteral(Take()) != n) throw Bad(); }
        Callee Resolve(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        void Member(string key, params string[] args)
        {
            var x = Take();
            if ((key.Contains("::.ctor") ? x.Code != Newobj : x.Code is not (Callvirt or ILOpCode.Call)) ||
                Resolve(x) is not { HasThis: true } c || c.Key != key || !args.SequenceEqual(c.TypeArgs)) throw Bad();
            RequireFrameworkMember(c);
        }
        Member(StackType + "::.ctor()Void", TextReferencePair);
        int frames = Store();
        if (m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(Op(Ldstr).Operand))) != "") throw Bad();
        Number(0);
        Member(Pair + "::.ctor(!0,!1)Void", "String", "Int32");
        int empty = Store();
        Load(empty);
        int state = Store();
        Number(0);
        int index = Store();
        if (Take() is not { Code: Br or Br_s } test) throw Bad();
        int head = Op(Ldarg_1).Pc;
        Load(index);
        Member("System.String::get_Chars(Int32)Char");
        int token = Store();
        if (new HashSet<int> { frames, empty, state, index, token }.Count != 5) throw Bad();

        // Explore both branch layouts emitted by the compilers. The stack
        // below represents evaluation operands, not the saved prefix. A pop
        // is safe on a balanced return. Depth never exceeds the input bound.
        int start = i;
        var targets = code.Select((x, j) => (x.Pc, j)).ToDictionary(x => x.Pc, x => x.j);
        (int End, int Saved) Trace(int kind)
        {
            i = start;
            bool pushed = false, popped = false;
            var values = new Stack<int>();
            for (; ; )
            {
                var x = Take();
                if (x.StoresLocal)
                {
                    if (new[] { frames, empty, state, index, token }.Contains(x.Local) || values.Count != 1 ||
                        values.Pop() != (kind == 2 ? -1 : empty) || pushed != (kind == 1) || popped != (kind == 2))
                        throw Bad();
                    return (i, x.Local);
                }
                if (x.LoadsLocal) { values.Push(x.Local); continue; }
                if (x.Code == Nop) continue;
                if (x.Code == Callvirt)
                {
                    i--;
                    if (values.Count == 2 && values.Peek() == state && !pushed)
                    {
                        values.Pop();
                        Member(StackType + "::Push(!0)Void", TextReferencePair);
                        if (values.Pop() != frames) throw Bad();
                        pushed = true;
                    }
                    else
                    {
                        Member(StackType + "::Pop()!0", TextReferencePair);
                        if (popped || !values.TryPop(out int source) || source != frames) throw Bad();
                        values.Push(-1);
                        popped = true;
                    }
                    continue;
                }
                bool jump = true;
                if (IntLiteral(x) is int c)
                {
                    if (!values.TryPop(out int operand) || operand != token ||
                        (c != (int)open && c != (int)close)) throw Bad();
                    bool equal = kind == (c == (int)open ? 1 : 2);
                    x = Take();
                    jump = x.Code switch { Beq or Beq_s => equal, Bne_un or Bne_un_s => !equal, _ => throw Bad() };
                }
                else if (x.Code is not (Br or Br_s)) throw Bad();
                if (!targets.TryGetValue(x.Target, out int j) || j < i) throw Bad();
                if (jump) i = j;
            }
        }
        var normal = Trace(0);
        if (Trace(1) != normal || Trace(2) != normal) throw Bad();
        foreach (int slot in new[] { state, normal.Saved })
        {
            Load(slot); Member(Pair + "::get_Item1()!0", "String", "Int32");
            Load(slot); Member(Pair + "::get_Item2()!1", "String", "Int32");
        }
        Load(token);
        var step = Resolve(Op(ILOpCode.Call));
        if (step is not
            {
                HasThis: false, Def: { } action, Sig.ReturnType: TextReferencePair,
                Sig.ParameterTypes: ["String", "Int32", "String", "Int32", "Char"]
            } ||
            action.M != m || !FoldMethod(step) || Contracts(action).Has || Store() != state) throw Bad();
        Load(index); Number(1); Op(Add);
        if (Store() != index || i >= code.Count || code[i].Pc != test.Target) throw Bad();
        Load(index); Op(Ldarg_1); Member("System.String::get_Length()Int32");
        if (Take() is not { Code: Blt or Blt_s } back || back.Target != head) throw Bad();
        Load(state); Member(Pair + "::get_Item1()!0", "String", "Int32"); Op(Ret);
        if (i != code.Count) throw Bad();
        return step;
    }
}
