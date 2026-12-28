sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        public void VerifyDistances(DistanceQuery query)
        {
            bool single = query.Single;
            var loop = ReadDistanceLoop(single);
            ReplayDistances(loop, query);
            if (failed) return;
            example = null;
            Val zero = Scalar(0), one = Scalar(1), none = Scalar(-1), limit = Scalar(query.Capacity);
            Val Fresh(string name) => S.Fresh("grid_" + name, 32);
            Val Plus(Val a) => S.Binary("bvadd", a, one);
            Val Minus(Val a) => S.Binary("bvsub", a, one);
            Cond All(params Cond[] terms) => terms.Aggregate(Cond.True, (a, b) => S.And(a, b));
            Cond Same(Val tuple, Val r, Val c, Val d)
            {
                var items = Parts(tuple);
                return All(Eq(items[0], r), Eq(items[1], c), Eq(items[2], d));
            }
            var rows = Fresh("rows"); var cols = Fresh("columns");
            var r = Fresh("row"); var c = Fresh("column"); var d = Fresh("distance");
            var value = Fresh("value"); var left = Fresh("remaining"); var last = Fresh("latest");
            var seen = S.FromCond(S.NonZero(S.Fresh("grid_seen", 1)));
            var p = new Point(rows, cols, r, c, d, value, seen, left, last);
            var shape = All(Le(one, rows), Le(rows, Scalar(query.Rows)), Le(one, cols), Le(cols, Scalar(query.Cols)));
            var cell = S.And(shape, Inside(p));
            var passable = Eq(value, Scalar(query.Passable));
            var source = Eq(value, Scalar(query.Sources ?? query.Passable));
            proof._bodyPaths.Add(cell);

            // For a raster scan, the prefix count is bounded by the number
            // of earlier cells. Every source starts in the FIFO at zero.
            // A single starting cell instead calls the normal marking step.
            var initial = p with { D = zero, Seen = zero, Last = zero };
            var seed = single ? All(cell, passable, Eq(left, zero)) : All(cell, Lt(left, limit));
            foreach (var path in DistanceStep(loop, single, Wave.Seed, initial, seed))
            {
                bool emitted = !path.Pending.IsEmpty;
                if (path.Pending.Count() > 1) throw Bad(loop.Start);
                Check(path.Guard, emitted ? S.And(source, Same(path.Pending.Peek(), r, c, zero)) : S.Not(source),
                    loop.Start, "wrong initial sources");
                Check(path.Guard, Eq(path.Get(LeftSlot), single ? zero : S.Ite(passable, Plus(left), left)),
                    loop.Start, "wrong initial target count");
                Check(path.Guard, Eq(path.Get(Tile), value), loop.Start, "modified a cell during initialization");
            }

            // A shortest path is simple, so there are fewer edges than
            // positions. At a pop, every remaining distance is either d
            // or d+1. Every predecessor with a smaller distance than d
            // has already had all its outgoing edges inspected.
            var popped = All(cell, Lt(d, limit));
            var tail = Fresh("tail"); var predecessor = Fresh("predecessor");
            var head = Fresh("next_head");
            var next = Plus(d);
            // A nonempty suffix has its new head between d and the old
            // tail. For an empty suffix the first append becomes the head.
            var suffix = All(Le(d, head), Le(head, tail), Le(tail, next));
            var layer = All(popped, Le(d, tail), S.Or(suffix, All(Eq(tail, d), Eq(head, next))),
                Le(d, predecessor), Lt(predecessor, limit));
            Check(layer, All(Le(tail, next), Le(head, next), Le(next, Plus(head)), Le(next, Plus(predecessor)),
                Lt(d, next), Le(next, limit)), loop.Pop, "invalid shortest path layer");
            var boundary = S.Or(S.Or(Eq(r, zero), Eq(c, zero)), S.Or(Eq(Plus(r), rows), Eq(Plus(c), cols)));
            var stop = single ? S.And(S.NonZero(d), boundary) : Cond.False;
            foreach (var path in DistanceStep(loop, single, Wave.Pop, p, popped))
            {
                if (path.Result != null || path.Pending.IsEmpty)
                {
                    var result = path.Result ?? path.Get(loop.Answer);
                    Check(path.Guard, All(stop, Eq(result, d), path.Pending.IsEmpty ? Cond.True : Cond.False),
                        loop.Pop, "incorrect early return");
                    continue;
                }
                Check(path.Guard, S.Not(stop), loop.Pop, "passed a minimum distance target");
                if (loop.Answer >= 0)
                    Check(path.Guard, Eq(path.Get(loop.Answer), none), loop.Pop, "premature queue exit");
                // Require set equality, allowing any permutation of the
                // four directions. Four distinct required moves and exactly
                // four calls also exclude duplicate attempts.
                if (path.Pending.Count() != 4) throw new Unsupported("expected four orthogonal moves");
                foreach (var (y, x) in new[] { (Minus(r), c), (Plus(r), c), (r, Minus(c)), (r, Plus(c)) })
                {
                    var covered = path.Pending.Aggregate(Cond.False, (acc, item) => S.Or(acc, Same(item, y, x, next)));
                    Check(path.Guard, covered, loop.Pop, "missing neighbour or incorrect distance");
                }
            }

            // Summarize the shared operation independently of the source
            // of a call. Arbitrary signed coordinates cover all four sides
            // of the rectangle and the initial call at distance zero.
            var add = All(Inside(p), passable, single ? Eq(seen, zero) : Cond.True);
            var visit = All(shape, Le(d, limit), Le(last, d), Le(left, limit),
                single ? Le(value, Scalar(char.MaxValue)) : S.Or(S.Not(add), Lt(zero, left)));
            foreach (var path in DistanceStep(loop, single, Wave.Visit, p, visit))
            {
                bool pushed = !path.Pending.IsEmpty;
                Check(path.Guard, pushed ? S.And(add, Same(path.Pending.Peek(), r, c, d)) : S.Not(add),
                    loop.Pop, "incorrect queue insertion");
                if (single)
                    Check(path.Guard, All(Eq(path.Get(SeenTile), S.Ite(add, one, seen)), Eq(path.Get(Tile), value)),
                        loop.Pop, "incorrect visited mark");
                else
                    Check(path.Guard, All(Eq(path.Get(Tile), S.Ite(add, Scalar(query.Sources!.Value), value)),
                        Eq(path.Get(LeftSlot), S.Ite(add, Minus(left), left)),
                        Eq(path.Get(TimeSlot), S.Ite(add, d, last))), loop.Pop, "incorrect discovery update");
            }
            // Each successful attempt consumes one unmarked cell. The
            // remaining count and maximum time therefore describe exactly
            // the initial targets still unseen and those already reached.
            // At exhaustion closure along edges rules out a missed path.
            proof.CheckFrontier((guard, holds, why, _) => Check(guard, holds, loop.Pop, why), code[loop.Pop].Pc);
            var final = All(shape, Le(left, limit), Le(last, limit),
                loop.Answer < 0 ? Eq(d, none) : S.Or(Eq(d, none), All(Lt(zero, d), Lt(d, limit))));
            foreach (var path in DistanceStep(loop, single, Wave.Finish, p, final))
                Check(path.Guard, Eq(path.Result!, single ? d : S.Ite(Eq(left, zero), last, none)),
                    loop.Exit, "wrong distance result");
        }
    }
}
