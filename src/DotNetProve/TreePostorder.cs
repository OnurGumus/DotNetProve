using System.Collections.Immutable;
using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;
using OpCode = System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record PostorderPlan(MethodRef Local, int Complete, int Finish);

    sealed partial class TraversalReader
    {
        public PostorderPlan ReadPostorder(BinaryFields fields)
        {
            string pair = "System.ValueTuple`2<" + fields.Node + ",Boolean>";
            void Work(string member) => Collection(Callvirt, Stack + "::" + member, pair);
            void Masks(string member) => Collection(Callvirt, Stack + "::" + member, "Int32");
            void Push(int ready)
            {
                Literal(ready);
                Library(Newobj, true, "System.ValueTuple`2::.ctor(!0,!1)Void", fields.Node, "Boolean");
                Work("Push(!0)Void");
            }
            Collection(Newobj, Stack + "::.ctor()Void", pair); int work = Bind();
            Collection(Newobj, Stack + "::.ctor()Void", "Int32"); int masks = Bind();
            Load(work); Arg(1); Push(0);
            Op(Ldnull); int answer = Bind(), test = Jump(Br, Br_s), pop = Here.Pc;
            Load(work); Work("Pop()!0"); var entry = Items(2, pair);
            int node = entry[0];
            Load(node); int present = Jump(Brtrue, Brtrue_s);
            Load(masks); Literal(0); Masks("Push(!0)Void"); Back(test, Br, Br_s);
            Target(present); Load(entry[1]); int visit = Jump(Brfalse, Brfalse_s);
            int finish = Here.Pc;
            for (int i = 2; i <= 3; ++i)
            {
                Load(node); Arg(i);
                if (Here.Code == Ceq) pos++;
                else Library(Call, false, "System.Object::ReferenceEquals(Object,Object)Boolean");
            }
            var helper = Helper("Int32", "Boolean", "Boolean");
            int here = Bind();
            Load(masks); Masks("Pop()!0"); Load(masks); Masks("Pop()!0");
            Op(OpCode.Or); Load(here); Op(OpCode.Or);
            int mask = Bind(); Load(mask); int complete = Constant(); int save = Jump(Bne_un, Bne_un_s);
            Load(node); Assign(answer); Back(test, Br, Br_s);
            Target(save); Load(masks); Load(mask); Masks("Push(!0)Void"); Back(test, Br, Br_s);

            Target(visit); Load(work); Load(node); Push(1);
            Load(work); Load(node); NodeField(fields.Right); Push(0);
            Load(work); Load(node); NodeField(fields.Left); Push(0);

            Target(test); if (Here.Code == Nop) pos++;
            Load(answer); int found = Jump(Brtrue, Brtrue_s);
            Load(work); Work("get_Count()Int32"); Literal(0);
            if (Here.Code == Cgt)
            {
                Op(Cgt); int both = Jump(Br, Br_s); Target(found); Literal(0); Target(both); Back(pop, Brtrue, Brtrue_s);
            }
            else { Back(pop, Bgt, Bgt_s); Target(found); }

            Load(answer); bool duplicate = Here.Code == Dup;
            if (duplicate) Op(Dup);
            int result = Jump(Brtrue, Brtrue_s);
            if (duplicate) Op(Pop);
            Op(Ldstr); Library(Newobj, true, "System.ArgumentException::.ctor(String)Void"); Op(Throw);
            Target(result); if (Here.Code == Nop) pos++;
            if (!duplicate) Load(answer);
            EndBody();
            return new(helper.Method, complete, finish);
        }
    }

    sealed partial class TreeInduction
    {
        // Execute the actual scalar helper on the entire domain. The two
        // targets are distinct, so both identity tests cannot hold at once.
        int LocalBits(MethodRef helper, int p, int q)
        {
            foreach (var x in proof.NodeBody(helper))
                if (x.Argument < 0 && IntLiteral(x) == null && !x.LoadsLocal && !x.StoresLocal &&
                    x.Code is not (Ret or Nop or Ceq or Cgt_un or Add or OpCode.Or) &&
                    !(x.Code.IsBranch() && x.Target > x.Pc))
                    throw new Unsupported("expected a pure target mask calculation");
            var result = proof.Run(helper, [Word(p), Word(q)], [], Cond.True, ImmutableDictionary<int, string>.Empty,
                checks: BodyChecks.NoOverflow | BodyChecks.NoThrow);
            if (result is not [{ Path.K: true, Value.K: { } bits }])
                throw new Unsupported("inconclusive target mask calculation");
            return unchecked((int)bits);
        }

        public void Postorder(PostorderPlan plan)
        {
            Domain(2);
            int pc = plan.Finish;
            int none = LocalBits(plan.Local, 0, 0);
            int first = LocalBits(plan.Local, 1, 0);
            int second = LocalBits(plan.Local, 0, 1);
            // A concrete two-node instance tests both premature and
            // missing answers without treating a failed invariant as a bug.
            if (second == plan.Complete || (first | second) != plan.Complete)
            {
                Refute("root p with single child q must return p", pc);
                return;
            }

            // A visit consumes one subtree. A null subtree immediately
            // pushes zero. For a present node the two visits are strictly
            // smaller and the finish frame lies below both. Each completed
            // child leaves one mask above the caller's unchanged stack.
            var zero = Word(0);
            var one = Word(1);
            var two = Word(2);
            var cap = Word(limit);
            var leftSize = Fresh("left_size");
            var rightSize = Fresh("right_size");
            var size = Plus(Plus(leftSize, rightSize), one);
            var tree = And(And(Between(leftSize, zero, cap), Between(rightSize, zero, cap)), Le(size, cap));
            Check(tree, And(Lt(leftSize, size), Lt(rightSize, size)), "child visit does not decrease", pc);
            // One unit for a null visit or a finish. Visiting a present
            // subtree of n nodes spends one of its 3n+1 units and assigns
            // the rest to its two children and its finish. Early success
            // can only shorten the traversal.
            Val Cost(Val nodes) => Plus(Plus(nodes, Plus(nodes, nodes)), one);
            var pending = Plus(Plus(Cost(leftSize), Cost(rightSize)), one);
            Check(tree, And(Le(one, pending), Eq(pending, Minus(Cost(size), one))),
                "postorder expansion fails to make progress", pc);
            var old = Fresh("saved_masks");
            var full = Plus(Plus(old, one), one);
            Check(Between(old, zero, cap), And(Le(two, full), Eq(Plus(Minus(full, two), one), Plus(old, one))),
                "finish frame consumed a saved mask", pc);

            // An already successful child terminates the loop immediately.
            // Otherwise each mask denotes neither target, p alone or q alone.
            // No two disjoint subtrees (or the root) share a target.
            var left = Fresh("left_mask");
            var right = Fresh("right_mask");
            var here = Fresh("local_identity");
            Cond Separate(Val a, Val b) => Or(Eq(a, zero), S.Not(Eq(a, b)));
            var valid = And(Between(here, zero, two), And(Between(left, zero, two), Between(right, zero, two)));
            var disjoint = And(Separate(left, right), And(Separate(left, here), Separate(right, here)));
            var step = And(valid, disjoint);
            var local = S.Ite(Eq(here, zero), Word(none), S.Ite(Eq(here, one), Word(first), Word(second)));
            var merged = S.Binary("bvor", S.Binary("bvor", left, right), local);
            Cond Contains(Val bit) => Or(Eq(here, bit), Or(Eq(left, bit), Eq(right, bit)));
            var expected = Plus(S.Ite(Contains(one), one, zero), S.Ite(Contains(two), two, zero));
            Check(step, Eq(merged, expected), "wrong target membership", pc);
            // Since no child contains both, the current node is the lowest
            // possible answer exactly when the subtree contains both.
            // The root contains both by assumption, excluding the throw.
            Check(step, Eq(S.FromCond(Eq(merged, Word(plan.Complete))), S.FromCond(And(Contains(one), Contains(two)))),
                "wrong common ancestor decision", pc);
        }
    }
}
