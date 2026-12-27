using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record PrefixPlan(bool Remove, int Call);

    sealed partial class TraversalReader
    {
        const string Frequencies = Map + "<Int64,Int32>";
        void StoreFrequency() => Library(Callvirt, true, Map + "::set_Item(!0,!1)Void", "Int64", "Int32");

        public PrefixPlan ReadPrefixes(BinaryFields fields)
        {
            Library(Newobj, true, Map + "::.ctor()Void", "Int64", "Int32"); int table = Bind();
            Load(table); Literal(0); Op(Conv_i8); Literal(1); StoreFrequency();
            Arg(1); Literal(0); Op(Conv_i8); Arg(2); Load(table);
            int pc = Here.Pc;
            var visit = Helper("Int32", fields.Node, "Int64", "Int32", Frequencies);
            EndBody();
            return new(visit.ReadVisit(fields), pc);
        }

        bool ReadVisit(BinaryFields fields)
        {
            void Lookup()
            {
                Literal(0);
                var call = ResolveCall(Call);
                proof.RequireFrameworkMember(call);
                if (call.HasThis || call.MethodArgs is not ["Int64", "Int32"] ||
                    call.TypeArgs.Length != 0 || call.Key != "System.Collections.Generic.CollectionExtensions::" +
                    "GetValueOrDefault(System.Collections.Generic.IReadOnlyDictionary`2<!!0,!!1>,!!0,!!1)!!1`2")
                    throw Bad("expected a zero-default prefix lookup, saw " + call.Key);
            }
            Arg(0); int present = Jump(Brtrue, Brtrue_s);
            Literal(0); Op(Ret); Target(present);
            Arg(1); Arg(0); NodeField(fields.Value); Op(Conv_i8); Op(Add); int prefix = Bind();
            Arg(3); Load(prefix); Arg(2); Op(Conv_i8); Op(Sub); Lookup();
            // C# can keep the running count on the evaluation stack.
            int total = Here.StoresLocal ? Bind() : -1;
            Arg(3); Load(prefix); Arg(3); Load(prefix); Lookup(); Literal(1); Op(Add); StoreFrequency();
            foreach (int link in new[] { fields.Left, fields.Right })
            {
                if (total >= 0) Load(total);
                Arg(0); NodeField(link); Load(prefix); Arg(2); Arg(3);
                if (ResolveCall(Call) is not { HasThis: false, MethodArgs: [], TypeArgs: [], Def: { } callee } ||
                    callee != frame.Method) throw Bad("expected recursion on a strict child");
                Op(Add);
                if (total >= 0) Assign(total);
            }
            Arg(3); Load(prefix); Arg(3); Load(prefix);
            Library(Callvirt, true, Map + "::get_Item(!0)!1", "Int64", "Int32");
            Literal(1); bool remove = Here.Code == Sub; Op(remove ? Sub : Add); StoreFrequency();
            if (total >= 0) Load(total);
            EndBody();
            return remove;
        }
    }

    sealed partial class TreeInduction
    {
        public void Prefixes(PrefixPlan plan)
        {
            Domain(0);
            int pc = plan.Call;
            if (!plan.Remove)
            {
                if (limit < 3) throw new Unsupported("prefix restoration requires a branching witness");
                Refute("zero root with two zero children, target 0 (expected 5 paths, returned 7)", pc);
                return;
            }
            // Every input field and target is a full signed int. A prefix
            // has at most limit terms. The widened sum, the lookup key and
            // the difference of any two such prefixes fit in Int64.
            Val Wide(long n) => Smt.Const(unchecked((ulong)n), 64);
            Val Long(string name) => S.Fresh("path_" + name, 64);
            long span = 1L << 31, max = span * limit;
            Cond Magnitude(Val x, long n) => Between(x, Wide(-n), Wide(n));
            var prior = Long("prior");
            var value = S.Resize(Fresh("value"), 64, true);
            var target = S.Resize(Fresh("target"), 64, true);
            var prefix = Plus(prior, value);
            var key = Long("key");
            var required = Minus(prefix, target);
            var step = Magnitude(prior, max - span);
            Check(step, And(Magnitude(prefix, max), Magnitude(required, max + span)),
                "prefix arithmetic exceeds its bound", pc);
            Check(And(step, Magnitude(key, max)), And(Magnitude(Minus(prefix, key), 2 * max),
                Eq(S.FromCond(Eq(key, required)), S.FromCond(Eq(Minus(prefix, key), target)))),
                "prefix lookup misses a downward path", pc);

            // For an arbitrary key the dictionary represents the number
            // of occurrences among the empty prefix and all strict ancestors.
            // Missing keys and stored zeros denote the same multiplicity.
            var zero = Word(0);
            var one = Word(1);
            var cap = Word(limit);
            var depth = Fresh("depth");
            var old = Fresh("occurrences");
            var slots = Plus(depth, one);
            var entry = And(Between(depth, zero, Minus(cap, one)), Between(old, zero, slots));
            var hit = Eq(key, prefix);
            var during = S.Ite(hit, Plus(old, one), old);
            Check(entry, Between(during, zero, Plus(slots, one)), "invalid child frequency", pc);
            // Both recursive calls restore every lookup by the induction
            // hypothesis. The entry for this prefix still exists on return.
            Check(And(entry, hit), Lt(zero, during), "cannot remove a missing prefix", pc);
            Check(entry, Eq(S.Ite(hit, Minus(during, one), during), old), "prefix leaked into a sibling", pc);

            // Nonempty paths partition by endpoint. Each endpoint has at
            // most limit starts. Bound a subtree by its node count times
            // limit, including starts above that subtree.
            var left = Fresh("left_nodes");
            var right = Fresh("right_nodes");
            var a = Fresh("left_count");
            var b = Fresh("right_count");
            var children = Plus(left, right);
            // A power-of-two allowance reduces the bit-vector product to
            // a shift. Use the exact limit if rounding it up would overflow.
            int allowance = (int)System.Numerics.BitOperations.RoundUpToPowerOf2((uint)limit);
            if ((long)allowance * limit > int.MaxValue) allowance = limit;
            Val Bound(Val nodes) => S.Binary("bvmul", nodes, Word(allowance));
            var sizes = And(And(Between(left, zero, cap), Between(right, zero, cap)), Lt(children, cap));
            var counts = And(Between(a, zero, Bound(left)), Between(b, zero, Bound(right)));
            var total = Plus(Plus(old, a), b);
            Check(And(entry, And(sizes, counts)), And(Between(Plus(old, a), zero, total),
                Between(total, zero, Bound(Plus(children, one)))), "subtree count exceeds its bound", pc);
        }
    }
}
