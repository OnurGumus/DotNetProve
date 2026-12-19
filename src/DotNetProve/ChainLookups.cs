sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // Index a sequence of arbitrary forward and backward intervals.
        // A node can occur more than once in a read-only projection.
        Val SelectNode(ChainLookup lookup)
        {
            List<Interval> Parts(ChainOrder order) => Intervals(order, "1", "(+ in_prefixLength 1)");
            string Term(string expr) => S.Term("Int", expr);
            string Size(Interval part) => Term($"(- {part.Hi} {part.Lo})");
            string Index()
            {
                if (lookup.Index is NodeNumber(var k)) return k < 0 ? "(- 1)" : k.ToString();
                if (lookup.Index is not ChainIndex(var counted, var subtract, var divisor)) throw BadNodeSpec();
                var length = Parts(counted).Aggregate("0", (sum, part) => Term($"(+ {sum} {Size(part)})"));
                var value = Term($"(- {length} {subtract})");
                // C# integer division truncates toward zero, including
                // when the counted snapshot is shorter than the offset.
                return divisor == 1 ? value :
                    Term($"(ite (< {value} 0) (- (div (- {value}) {divisor})) (div {value} {divisor}))");
            }

            string remaining = Index();
            string result = "0";
            foreach (var part in Parts(lookup.Source))
            {
                var size = Size(part);
                var id = part.Backwards ? $"(- {part.Hi} 1 {remaining})" : $"(+ {part.Lo} {remaining})";
                result = Term($"(ite (and (<= 0 {remaining}) (< {remaining} {size})) {id} {result})");
                remaining = Term($"(- {remaining} {size})");
            }
            return Identity(result);
        }

        public void VerifyLookup(ChainLookup lookup)
        {
            ReadWalk();
            S.Defs.Append("(declare-const in_prefixLength Int)\n(declare-const walk_step Int)\n");
            // Validate and bound expression expansion before replaying it.
            var expected = SelectNode(lookup);
            Val Witness(int size)
            {
                int index = lookup.Index switch
                {
                    NodeNumber(var k) => k,
                    ChainIndex(var counted, var subtract, var divisor) =>
                        (ConcreteOrder(counted, size).Count() - subtract) / divisor,
                    _ => throw BadNodeSpec()
                };
                return ConcreteOrder(lookup.Source, size).ElementAtOrDefault(index) ?? Nil;
            }
            var live = new Dictionary<int, int>();
            for (int size = 0; size <= 9 && !failed; size++)
                SampleWalk(size, 0, false, false, Witness(size), live);
            if (header >= 0 && !failed)
            {
                int size = 2 * code.Count + 1;
                SampleWalk(size, 0, false, true, Witness(size));
            }
            if (failed) return;

            example = null;
            nullId = Identity("0");
            proof._inputs.Add(("in_prefixLength", new Slot(64, 64, false), 64));
            VerifyDistances(false, null, (path, exact) =>
                Check(path.Guard, Eq(path.Result!, expected), path.ReturnedAt, "wrong node identity", exact),
                boundCursors: true, liveLengths: live);
        }
    }
}
