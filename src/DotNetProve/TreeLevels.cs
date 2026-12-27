using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record LevelPlan(bool View, int Offset, bool Subtract, bool Ties, int Drain, int Update);

    sealed partial class TraversalReader
    {
        // Both traversals read the queue length exactly once per level.
        // F# sometimes jumps to the non-null arm and around the empty arm.
        public LevelPlan ReadLevels(BinaryFields fields, bool view)
        {
            int list = -1, level = -1, answer = -1, best = -1, sum = -1;
            void Work(string member) => Collection(Callvirt, Queue + "::" + member, fields.Node);
            int SkipNull()
            {
                if (Here.Code is Brfalse or Brfalse_s) return Take().Target;
                int present = Jump(Brtrue, Brtrue_s), skip = Jump(Br, Br_s);
                Target(present);
                return skip;
            }
            const string values = "System.Collections.Generic.List`1";
            if (view)
            {
                Collection(Newobj, values + "::.ctor()Void", "Int32"); list = Bind();
            }
            Collection(Newobj, Queue + "::.ctor()Void", fields.Node); int queue = Bind();
            int empty = -1;
            if (view) { Input(); empty = SkipNull(); }
            Load(queue); Input(); Work("Enqueue(!0)Void");
            // The null arm either jumps directly to the drain test or
            // joins immediately before the branch to it.
            if (view && Here.Target != empty) Join(empty);
            if (!view)
            {
                Literal(0); level = Bind(); Literal(0); answer = Bind(); Literal(int.MinValue); best = Bind();
            }
            int drain = Jump(Br, Br_s), body = Here.Pc;
            if (!view) { Advance(level); Literal(0); sum = Bind(); }
            Load(queue); Work("get_Count()Int32"); int width = Bind();
            Literal(0); int i = Bind(), test = Jump(Br, Br_s), pop = Here.Pc;
            Load(queue); Work("Dequeue()!0"); int current = Bind();
            int update = Here.Pc, offset = 0;
            bool subtract = false, ties = false;
            if (view)
            {
                Load(i); offset = Constant(); Op(Add); Load(width);
                int skip = Jump(Bne_un, Bne_un_s);
                Load(list); Load(current); NodeField(fields.Value);
                Collection(Callvirt, values + "::Add(!0)Void", "Int32"); Join(skip);
            }
            else
            {
                Load(sum); Load(current); NodeField(fields.Value);
                subtract = Here.Code == Sub; Op(subtract ? Sub : Add); Assign(sum);
            }
            foreach (int link in new[] { fields.Left, fields.Right })
            {
                Load(current); NodeField(link); int skip = SkipNull();
                Load(queue); Load(current); NodeField(link); Work("Enqueue(!0)Void"); Join(skip);
            }
            Advance(i); Target(test); Load(i); Load(width); Back(pop, Blt, Blt_s);
            if (!view)
            {
                Load(sum); Load(best);
                ties = Here.Code is Blt or Blt_s;
                int keep = ties ? Take().Target : Jump(Ble, Ble_s);
                Load(sum); Assign(best); Load(level); Assign(answer); Join(keep);
            }
            Target(drain); Load(queue); Work("get_Count()Int32"); Literal(0); Back(body, Bgt, Bgt_s);
            Load(view ? list : answer); EndBody();
            return new(view, offset, subtract, ties, drain, update);
        }
    }

    sealed partial class TreeInduction
    {
        public void Levels(LevelPlan plan, int bound)
        {
            Domain(plan.View ? 0 : 1);
            var zero = Word(0);
            var one = Word(1);
            var cap = Word(limit);
            if (plan.View && plan.Offset != 1)
            {
                Refute("missing rightmost value on a one-node tree", plan.Update);
                return;
            }
            if (plan.Ties || plan.Subtract)
            {
                if (limit < 2 || !plan.Ties && bound == 0)
                    throw new Unsupported("no distinguishing pair of levels within the stated bounds");
                Refute(plan.Ties ? "two equal levels must select level one" :
                    "root 0 with child 1 must select level two", plan.Update);
                return;
            }
            // Every child has exactly one parent. Thus each enqueue
            // discovers a fresh node and every non-root is reached once.
            proof.CheckWorklist(cap, Check, plan.Drain);
            var width = Fresh("width");
            var i = Fresh("index");
            var children = Fresh("children");
            var added = Fresh("added");
            var position = Fresh("position");
            var remaining = Minus(width, i);
            var step = And(Between(width, one, cap), Between(i, zero, Minus(width, one)));
            var queue = And(step, And(Between(children, zero, Plus(i, i)), Between(added, zero, Word(2))));
            var before = Plus(remaining, children);
            var after = Plus(Minus(before, one), added);
            // An arbitrary old entry retains its segment on a pop. The
            // reader checks left then right, so appending children preserves
            // the order of the next level even when one link is absent.
            Check(And(queue, And(Le(one, position), Lt(position, before))),
                Eq(S.FromCond(Lt(position, remaining)), S.FromCond(Lt(Minus(position, one), Minus(remaining, one)))),
                "a child entered the current level", plan.Drain);
            var last = Eq(Plus(i, one), width);
            Check(queue, Eq(S.FromCond(last), S.FromCond(Eq(after, Plus(children, added)))),
                "incorrect level boundary", plan.Drain);
            if (plan.View)
            {
                Check(step, Eq(S.FromCond(Eq(Plus(i, Word(plan.Offset)), width)), S.FromCond(Eq(remaining, one))),
                    "selected a non-final node", plan.Update);
                return;
            }

            // The absolute budget starts at zero and grows by bound on
            // each addition. At most limit such additions occur per level.
            int max = limit * bound;
            var budget = Fresh("budget");
            var sum = Fresh("sum");
            var value = Fresh("value");
            var entry = And(Between(budget, zero, Word(max - bound)),
                And(Between(sum, Minus(zero, budget), budget), Between(value, Word(-bound), Word(bound))));
            var next = Plus(sum, value);
            var allowance = Plus(budget, Word(bound));
            Check(entry, And(Le(allowance, Word(max)), Between(next, Minus(zero, allowance), allowance)),
                "invalid level sum", plan.Update);

            // Before a comparison the saved total dominates every earlier
            // level, with the first index attaining it. A tie must keep it.
            var best = Fresh("best");
            var earlier = Fresh("earlier");
            var valid = Between(sum, Word(-max), Word(max));
            Check(valid, Lt(Word(int.MinValue), sum), "first level was not selected", plan.Update);
            var replace = Lt(best, sum);
            var improved = S.Ite(replace, sum, best);
            var history = And(valid, And(Between(best, Word(-max), Word(max)), Le(earlier, best)));
            Check(history, And(Le(earlier, improved), Le(sum, improved)), "lost the maximum", plan.Update);
            var level = Fresh("level");
            var winner = Fresh("winner");
            var firstLevel = And(Eq(level, one), And(Eq(winner, zero), Eq(best, Word(int.MinValue))));
            var later = And(Between(level, Word(2), cap), And(Between(winner, one, Minus(level, one)), history));
            var index = S.Ite(replace, level, winner);
            var atLevel = And(valid, Or(firstLevel, later));
            Check(atLevel, Between(index, one, level), "invalid one-based level", plan.Update);
            Check(atLevel, Eq(S.FromCond(Eq(index, level)), S.FromCond(Or(Eq(level, one), Lt(best, sum)))),
                "lost the earliest maximum", plan.Update);
        }
    }
}
