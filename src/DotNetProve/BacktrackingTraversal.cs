using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string DigitRow = "System.Collections.Generic.IList`1<Int32>";
    const string DigitRows = "System.Collections.Generic.IList`1<" + DigitRow + ">";

    bool TryBacktracking(MethodRef spec, ImmutableArray<string> args)
    {
        bool phone = args is ["String"];
        if (!phone && args is not ["Int32", "Int32"]) return false;
        var m = spec.M;
        var md = m.R.GetMethodDefinition(spec.H);
        if (md.RelativeVirtualAddress == 0) return false;
        var frame = new Frame { Method = spec, Il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader() };
        int n = args.Length;
        string domain = phone ? "Prove::KeypadDigits(String)Boolean" : "Prove::DigitSumInput(Int32,Int32)Boolean";
        string result = phone ? "System.Collections.Generic.IList`1<String>" : DigitRows;
        string query = phone ? $"Prove::KeypadWords(String,{result})Boolean" : $"Prove::DigitSubsets(Int32,Int32,{result})Boolean";
        Callee Target(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        bool Marker(Instruction x, string key) => x.Code == ILOpCode.Call &&
            Target(x) is { HasThis: false, Key: var name } && name == key;
        if (Instructions(frame, false) is not { } raw || raw.Count <= n ||
            raw[0].Argument != 0 || !Marker(raw[n], domain)) return false;

        var code = NodeBody(spec);
        bool Inputs(int start) => Enumerable.Range(0, n).All(i => code[start + i].Argument == i);
        if (md.GetGenericParameters().Count != 0 || code.Count != 3 * n + 6 ||
            !Inputs(0) || code[n] != raw[n] || !Marker(code[n + 1], "Prove::Assume(Boolean)Void") ||
            !Inputs(n + 2) || code[2 * n + 2] is not { Code: Newobj } create || !Inputs(2 * n + 3) ||
            code[^3] is not { Code: ILOpCode.Call or Callvirt } call || !Marker(code[^2], query) || code[^1].Code != Ret)
            throw new Unsupported("expected the backtracking domain and a direct comparison with the result");

        var method = StatelessReceiver(Target(create), Target(call), args, result);
        var body = new Frame { Method = method, Il = method.M.Pe.GetMethodBody(
            method.M.R.GetMethodDefinition(method.H).RelativeVirtualAddress).GetILReader() };
        var reader = new TraversalReader(this, body, NodeBody(method), 1, "backtracking");
        var plan = reader.ReadSearch(phone);
        var induction = new SearchProof(this, plan);
        if (phone) induction.Spellings();
        else induction.Subsets();
        return true;
    }

    sealed record SearchPlan(MethodRef Worker, int Loop, int First, MethodRef Guard, MethodRef? Letter = null);

    sealed partial class TraversalReader
    {
        const string Results = "System.Collections.Generic.List`1";

        public SearchPlan ReadSearch(bool phone)
        {
            string element = phone ? "String" : DigitRow;
            string list = Results + "<" + element + ">";
            Collection(Newobj, Results + "::.ctor()Void", element);
            int output = Bind();
            SearchPlan plan;
            if (phone)
            {
                Input(); TextLength(); int empty = Jump(Brfalse, Brfalse_s);
                Input(); Input(); TextLength(); Allocate("Char"); Load(output); Literal(0);
                plan = Helper("Void", "String", "Char[]", list, "Int32").ReadVisit(list);
                Join(empty);
            }
            else
            {
                Input(); Allocate("Int32"); Load(output); int first = Constant(); Arg(1); Arg(2);
                plan = Helper("Void", "Int32[]", list, "Int32", "Int32", "Int32").ReadChoose(list, first);
            }
            Load(output); EndBody();
            return plan;
        }

        // Only acyclic scalar arithmetic can affect the guard or mapping.
        // Execute the actual helper on symbolic arguments in SearchProof.
        MethodRef ScalarStep()
        {
            foreach (var x in code)
                if (x.Argument < 0 && !x.LoadsLocal && !x.StoresLocal && IntLiteral(x) == null &&
                    !(x.Code.IsBranch() && x.Target > x.Pc) &&
                    x.Code is not (Ret or Add or Sub or Mul or Conv_i4 or Conv_u2 or Ceq or Clt or Cgt or Nop))
                    throw Bad("expected a scalar search helper");
            return Method;
        }

        SearchPlan ReadVisit(string list)
        {
            Arg(3); Arg(0); TextLength(); int step = Jump(Bne_un, Bne_un_s);
            Arg(2); Arg(1); Library(Newobj, true, "System.String::.ctor(Char[])Void");
            Collection(Callvirt, Results + "::Add(!0)Void", "String"); Op(Ret);
            Target(step); Arg(0); Arg(3); Library(Callvirt, true, "System.String::get_Chars(Int32)Char");
            int key = Bind(), first = Constant(), i = Bind(), test = Jump(Br, Br_s), loop = Here.Pc;
            Arg(1); Arg(3); Load(key); Load(i);
            var letter = Helper("Char", "Char", "Int32").ScalarStep();
            Op(Stelem_i2);
            Arg(0); Arg(1); Arg(2); Arg(3); Literal(1); Op(Add);
            if (Helper("Void", "String", "Char[]", list, "Int32").Method != Method)
                throw Bad("expected recursion on the next slot");
            Advance(i); Target(test); Load(i); Load(key);
            var width = Helper("Int32", "Char").ScalarStep();
            Back(loop, Blt, Blt_s); EndBody();
            return new(Method, loop, first, width, letter);
        }

        SearchPlan ReadChoose(string list, int first)
        {
            Arg(3); int step = Jump(Brtrue, Brtrue_s);
            Arg(4); int skip = Jump(Brtrue, Brtrue_s);
            Arg(1); Arg(0); Helper("Int32[]", "Int32[]").ReadDigitCopy();
            Collection(Callvirt, Results + "::Add(!0)Void", DigitRow);
            if (Here.Pc != skip) Op(Ret);
            Target(skip); Op(Ret);
            Target(step); Arg(2);
            int d = Bind(), test = Jump(Br, Br_s), loop = Here.Pc;
            Arg(0); Arg(0); ArrayLength(); Arg(3); Op(Sub); Load(d); Op(Stelem_i4);
            Arg(0); Arg(1); Load(d); Literal(1); Op(Add);
            Arg(3); Literal(1); Op(Sub); Arg(4); Load(d); Op(Sub);
            if (Helper("Void", "Int32[]", list, "Int32", "Int32", "Int32").Method != Method)
                throw Bad("expected recursion on the remaining budgets");
            Advance(d); Target(test); Load(d); Arg(3); Arg(4);
            var guard = Helper("Boolean", "Int32", "Int32", "Int32").ScalarStep();
            Back(loop, Brtrue, Brtrue_s); EndBody();
            return new(Method, loop, first, guard);
        }

        void ReadDigitCopy()
        {
            Arg(0);
            var span = ResolveCall(ILOpCode.Call);
            proof.RequireFrameworkMember(span);
            if (span is not { HasThis: false, Key: ArrayAsSpanFull, MethodArgs: ["Int32"], TypeArgs: [] })
                throw Bad("expected a span over the whole row");
            if (Bind() != Address()) throw Bad("expected the same span");
            Library(ILOpCode.Call, true, "System.Span`1::ToArray()!0[]", "Int32"); EndBody();
        }
    }
}
