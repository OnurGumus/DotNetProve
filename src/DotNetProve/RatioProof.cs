using System.Collections.Immutable;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class TraversalReader
    {
        // Read the complete conversion. In particular no floating-point
        // operation is allowed between DivRem and the final power of two.
        bool ReadRounding()
        {
            void Bits(int i)
            {
                if (Here.Code is not (Ldarga_s or Ldarga) || Take().Operand != i)
                    throw Bad("expected a fraction argument address");
                BigOp("GetBitLength()Int64", true);
            }
            void Max() => Library(Call, false, "System.Math::Max(Int32,Int32)Int32");
            void Align(int value, int exp)
            {
                Arg(value); Literal(0); Load(exp);
                if (value == 0) Op(Neg);
                Max(); BigOp(Shift);
            }
            void LocalAddress(int slot)
            {
                if (Address() != slot) throw Bad("unexpected fraction local");
            }
            void Compare(int a, int b)
            {
                LocalAddress(a); Load(b); BigOp("CompareTo(" + Big + ")Int32", true);
            }

            Bits(0); Bits(1); Op(Sub); Op(Conv_i4); int e = Bind();
            Align(0, e); int a = Bind(); Align(1, e); int b = Bind();
            Compare(a, b); Literal(0); int ok = Jump(Bge, Bge_s);
            Load(e); Literal(1); Op(Sub); Assign(e); Join(ok);
            Literal(-1074); Load(e); Literal(52); Op(Sub); Max(); int unit = Bind();
            Align(0, unit); int dividend = Here.StoresLocal ? Bind() : -1;
            Align(1, unit); int divisor = Bind();
            int remainder;
            if (dividend >= 0)
            {
                BigOp("get_Zero()" + Big); remainder = Bind();
                Load(dividend); Load(divisor); LocalAddress(remainder);
            }
            else { Load(divisor); remainder = FreshAddress(); }
            BigOp("DivRem(" + Big + "," + Big + "," + Big + "&)" + Big); int q = Bind();
            Load(remainder); Literal(1); BigOp(Shift); int twice = Bind();
            Compare(twice, divisor); int comparison = Bind();
            Load(comparison); Literal(0);
            bool allUp = Here.Code is Bge or Bge_s;
            int up = allUp ? Take().Target : Jump(Bgt, Bgt_s);
            Load(comparison); int no = Jump(Brtrue, Brtrue_s);
            LocalAddress(q); BigOp("get_IsEven()Boolean", true);
            if (Here.Code == Ldc_i4_0)
            {
                Literal(0); Op(Ceq); int merge = Jump(Br, Br_s);
                Target(no); Literal(0); Target(merge); no = Jump(Brfalse, Brfalse_s);
            }
            else Back(no, Brtrue, Brtrue_s);
            Target(up); Load(q); One(); BigOp("op_Addition(" + Big + "," + Big + ")" + Big);
            Assign(q); Join(no);
            Load(q); BigOp("op_Explicit(" + Big + ")Double");
            if (Here.Code == Conv_r8) pos++;
            Load(unit); Library(Call, false, Scale); EndBody();
            return allUp;
        }
    }

    void ProveRatios(MethodRef method, RatioPlan plan)
    {
        if (plan.Precision != 52) throw new Unsupported("expected the binary64 fraction width");
        var state = new State { Path = Cond.True, Stack = [], Mem = ImmutableDictionary<int, string>.Empty };
        void Check(Cond path, Cond property, string why, int pc) =>
            Oblige(state.Fork(pc, path), property, "graph induction: " + why, method, pc);
        Val Word(int n) => Smt.Const(unchecked((uint)n), 32);
        Val Fresh(string name) => _s.Fresh("ratio_" + name, 32);
        Cond Le(Val a, Val b) => _s.Compare("bvsle", a, b);
        Cond And(Cond a, Cond b) => _s.And(a, b);
        Cond Range(Val a, int lo, int hi) => And(Le(Word(lo), a), Le(a, Word(hi)));
        Val Plus(Val x, Val y) => _s.Binary("bvadd", x, y);
        Val Minus(Val x, Val y) => _s.Binary("bvsub", x, y);
        var size = And(Range(Fresh("equations"), 1, 20), Range(Fresh("queries"), 1, 20));
        _bodyPaths.Add(size);
        int pc = plan.Edge;
        if (!plan.Reciprocal)
        {
            Oblige(state, Cond.False, "wrong reverse ratio on a/b = 2, query b/a (expected 0.5, returned 2)", method, pc);
            return;
        }
        if (plan.RoundAllTiesUp)
        {
            // The exact product is 1.5 + 4.5 ulps. Four is even.
            Oblige(state, Cond.False, "wrong tie on a/b = 1.0000000000000007, b/c = 1.5, query a/c (expected 1.5000000000000009, returned 1.5000000000000011)", method, pc);
            return;
        }
        CheckFrontier(Check, pc);
        CheckWorklist(Word(40), Check, pc);

        // A binary64 significand has at most 53 significant bits. Scaling
        // to exponent 52 thus produces an exact positive integer, including
        // for subnormals. Both orientations use this same pair of integers.
        var exp = Fresh("ilogb");
        var shift = Minus(Word(plan.Precision), exp);
        Check(Range(exp, -1074, 4), Range(shift, 48, 1126), "invalid edge scale", pc);

        // Represent each name by its positive value in any consistent
        // assignment. Track the signed multiplicity of one arbitrary name
        // in a product of these values. An edge contributes +1 for its
        // numerator and -1 for its denominator. At most 20 factors occur,
        // so additive cancellation is exact in these signed words.
        Val Occurs(string name) => _s.FromCond(_s.NonZero(_s.Fresh("name_" + name, 1)));
        Cond Eq(Val a, Val b) => _s.Compare("=", a, b);
        var source = Occurs("source");
        var from = Occurs("from");
        var to = Occurs("to");
        var reverse = _s.NonZero(_s.Fresh("reverse_edge", 1));
        var current = _s.Ite(reverse, to, from);
        var next = _s.Ite(reverse, from, to);
        var factor = _s.Ite(reverse, Minus(to, from), Minus(from, to));
        var product = Fresh("multiplicity");
        Check(Cond.True, Eq(Word(0), Minus(source, source)), "source ratio is not one", pc);
        Check(Eq(product, Minus(source, current)), Eq(Plus(product, factor), Minus(source, next)),
            "path extension does not cancel its intermediate name", pc);

        // Seen-on-enqueue makes each path simple, hence at most 20
        // edges. Each factor has at most 1127 bits.
        var depth = Fresh("depth");
        var bits = Fresh("bits");
        Val Bound(Val d) => Plus(Word(1), _s.Binary("bvmul", d, Word(1127)));
        var step = And(Range(depth, 0, 19), And(Le(Word(1), bits), Le(bits, Bound(depth))));
        Check(step, Le(Plus(bits, Word(1127)), Bound(Plus(depth, Word(1)))), "path product exceeds bit bound", pc);

        // Exact positive N,D satisfy 2^(delta-1) < N/D < 2^(delta+1).
        // Comparing the aligned integers selects the right binade. The
        // resulting unit bounds the scaled quotient below 2^53, so even
        // an increment to 2^53 converts exactly to double.
        var n = Fresh("numerator_bits");
        var d = Fresh("denominator_bits");
        var delta = Minus(n, d);
        var lower = _s.NonZero(_s.Fresh("ratio_lower", 1));
        var e = _s.Ite(lower, Minus(delta, Word(1)), delta);
        var normal = Minus(e, Word(52));
        var unit = _s.Ite(Le(normal, Word(-1074)), Word(-1074), normal);
        var lengths = And(Range(n, 1, 22541), Range(d, 1, 22541));
        Check(lengths, And(Range(delta, -22540, 22540), Range(unit, -1074, 22488)),
            "invalid normalization shift", pc);
        Check(lengths, Le(Minus(e, unit), Word(52)), "inexact final significand conversion", pc);

        // CompareTo reports the sign of 2 * remainder - divisor. A
        // non-tie must select the closer integer. At a tie the chosen
        // integer must be even. No particular nonzero return is required.
        var comparison = Fresh("comparison");
        var odd = _s.NonZero(_s.Fresh("ratio_odd", 1));
        var tie = _s.Compare("=", comparison, Word(0));
        var greater = _s.Compare("bvsgt", comparison, Word(0));
        var up = _s.Or(greater, And(tie, odd));
        var parity = _s.Ite(up, _s.FromCond(_s.Not(odd)), _s.FromCond(odd));
        Check(tie, _s.Not(_s.NonZero(parity)), "halfway result is odd", pc);
        Check(_s.Not(tie), _s.Compare("=", _s.FromCond(up), _s.FromCond(greater)), "rounded away from nearest", pc);
    }
}
