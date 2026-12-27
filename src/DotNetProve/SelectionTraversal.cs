using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string SuggestionRow = "System.Collections.Generic.IList`1<String>";
    const string SuggestionRows = "System.Collections.Generic.IList`1<" + SuggestionRow + ">";

    bool TrySelectionSpec(MethodRef spec, ImmutableArray<string> args)
    {
        var (kind, domain, query) = args switch
        {
            ["Int32[]", "Int32[]", "Int32"] => ("score", "ScoredPairs", "MaximumScore"),
            ["Int32[]", "Int32", "Int32"] => ("hiring", "HiringWindow", "HiringCost"),
            ["String[]", "String"] => ("suggestion", "ProductSearch", "PrefixSuggestions"),
            _ => ("", "", "")
        };
        if (kind == "") return false;
        var m = spec.M;
        var md = m.R.GetMethodDefinition(spec.H);
        if (md.RelativeVirtualAddress == 0) return false;
        var frame = new Frame { Method = spec, Il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader() };
        int arity = args.Length;
        string types = string.Join(",", args);
        string result = kind == "suggestion" ? SuggestionRows : "Int64";
        bool Marker(Instruction x, string key) => x.Code == ILOpCode.Call &&
            world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)) is { HasThis: false, Key: var name } && name == key;
        if (Instructions(frame, false) is not { } raw || raw.Count <= arity + 2 ||
            raw[0].Argument != 0 || !Marker(raw[arity + 2], $"Prove::{domain}({types},Int32,Int32)Boolean")) return false;

        var code = NodeBody(spec);
        bool Inputs(int start) => Enumerable.Range(0, arity).All(i => code[start + i].Argument == i);
        if (md.GetGenericParameters().Count != 0 || code.Count != 3 * arity + 8 ||
            !Inputs(0) || !Inputs(arity + 4) || !Inputs(2 * arity + 5) ||
            code[arity + 2] != raw[arity + 2] || !Marker(code[arity + 3], "Prove::Assume(Boolean)Void") ||
            code[2 * arity + 4] is not { Code: Newobj } create ||
            code[^3] is not { Code: ILOpCode.Call or Callvirt } invoke ||
            !Marker(code[^2], $"Prove::{query}({types},{result})Boolean") || code[^1].Code != Ret ||
            IntLiteral(code[arity]) is not int limit || limit is < 1 or > 100000 ||
            IntLiteral(code[arity + 1]) is not int bound || bound is < 1 or > 100000)
            throw new Unsupported($"expected bounded {kind} inputs and a direct comparison with the result");
        var method = StatelessReceiver(world.Resolve(m, MetadataTokens.EntityHandle(create.Operand)),
            world.Resolve(m, MetadataTokens.EntityHandle(invoke.Operand)), args, result);
        var body = new Frame { Method = method, Il = method.M.Pe.GetMethodBody(
            method.M.R.GetMethodDefinition(method.H).RelativeVirtualAddress).GetILReader() };
        var reader = new TraversalReader(this, body, NodeBody(method), 1, kind);
        var proof = new SelectionProof(this, method, limit, bound);
        if (kind == "score") proof.Score(reader.ReadScore());
        else if (kind == "hiring") proof.Hiring(reader.ReadHiring());
        else proof.Suggestions(reader.ReadSuggestions());
        return true;
    }

    sealed partial class TraversalReader
    {
        void Heap(ILOpCode op, string member, string priority = "Int32") =>
            Library(op, true, "System.Collections.Generic.PriorityQueue`2" + member, "Int32", priority);

        void Sort(string signature, params string[] types)
        {
            var sort = ResolveCall(ILOpCode.Call);
            proof.RequireFrameworkMember(sort);
            if (sort.HasThis || sort.Key != "System.Array::Sort" + signature ||
                !sort.MethodArgs.SequenceEqual(types) || sort.TypeArgs.Length != 0)
                throw Bad($"unexpected sort {sort.Key}");
        }

        void Decrement(int slot) { Load(slot); Literal(1); Op(Sub); Assign(slot); }
        void ArrayLength() { Op(Ldlen); Op(Conv_i4); }

        // Two consecutive while loops with short-circuit bounds. C#
        // enters at the test and branches directly to the second test.
        // F# first jumps to the test and materializes a Boolean guard.
        int WindowLoops(Action<bool> step, Func<bool, int> guard, bool negate)
        {
            bool jump = Here.Code is Br or Br_s;
            int start = Here.Pc;
            int entry = jump ? Take().Target : -1;
            int exit = -1;
            foreach (bool left in new[] { true, false })
            {
                int loop = Here.Pc;
                step(left);
                if (entry >= 0) Target(entry);
                else start = Here.Pc;
                if (exit >= 0) Target(exit);
                if (Here.Code == Nop) Op(Nop);
                exit = guard(left);
                if (jump)
                {
                    if (negate) { Literal(0); Op(Ceq); }
                    int join = Jump(Br, Br_s);
                    Target(exit); Literal(0); Target(join);
                    Back(loop, Brtrue, Brtrue_s);
                    exit = -1;
                }
                else if (negate) Back(loop, Brfalse, Brfalse_s);
                else Back(loop, Brtrue, Brtrue_s);
                if (left) entry = Jump(Br, Br_s);
            }
            if (exit >= 0) Target(exit);
            return start;
        }

        public (int Pc, int Take) ReadSuggestions()
        {
            const string list = "System.Collections.Generic.List`1";
            void Index()
            {
                if (Here.Code == Ldelem_ref) Op(Ldelem_ref);
                else if (Here.Code != Ldelem || Module.TypeName(MetadataTokens.EntityHandle(Take().Operand)) != "System.String")
                    throw Bad("expected a product");
            }
            Input(); Library(ILOpCode.Call, false, "System.StringComparer::get_Ordinal()System.StringComparer");
            Sort("(!!0[],System.Collections.Generic.IComparer`1<!!0>)Void`1", "String");
            Collection(Newobj, list + "::.ctor()Void", SuggestionRow); int result = Bind();
            Literal(0); int left = Bind(); Input(); ArrayLength(); int right = Bind();
            Literal(0); int i = Bind(), test = Jump(Br, Br_s);
            int start = WindowLoops(front => { if (front) Advance(left); else Decrement(right); }, front =>
            {
                Load(left); Load(right); int empty = Jump(Bge, Bge_s);
                Input();
                if (front) Load(left);
                else { Load(right); Literal(1); Op(Sub); }
                Index(); Arg(2); Load(i);
                Helper("Boolean", "String", "String", "Int32").ReadPrefixMatch();
                return empty;
            }, true);
            Collection(Newobj, list + "::.ctor()Void", "String"); int row = Bind();
            Load(left); Load(right); int take = Helper("Int32", "Int32", "Int32").ReadPrefixLimit();
            int end = Bind(); Load(left); int j = Bind(), rowTest = Jump(Br, Br_s), copy = Here.Pc;
            Load(row); Input(); Load(j); Index(); Collection(Callvirt, list + "::Add(!0)Void", "String");
            Advance(j); Target(rowTest); Load(j); Load(end); Back(copy, Blt, Blt_s);
            Load(result); Load(row); Collection(Callvirt, list + "::Add(!0)Void", SuggestionRow);
            Advance(i); Target(test); Load(i); Arg(2); TextLength(); Back(start, Blt, Blt_s);
            Load(result); EndBody();
            return (start, take);
        }

        void ReadPrefixMatch()
        {
            Arg(2); Arg(0); TextLength(); int empty = Jump(Bge, Bge_s);
            for (int arg = 0; arg < 2; arg++)
            {
                Arg(arg); Arg(2); Library(Callvirt, true, "System.String::get_Chars(Int32)Char");
            }
            Op(Ceq); Op(Ret); Target(empty); Literal(0); EndBody();
        }

        int ReadPrefixLimit()
        {
            Arg(0); int take = Constant(); Op(Add);
            if (Here.StoresLocal)
            {
                int end = Bind();
                Load(end); Arg(1); int cap = Jump(Bge, Bge_s); Load(end); Op(Ret); Target(cap); Arg(1);
            }
            else { Arg(1); Library(ILOpCode.Call, false, "System.Math::Min(Int32,Int32)Int32"); }
            EndBody();
            return take;
        }
    }
}
