using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        sealed record LevelLoop(int Queue, int Result, int Outer, int Test, int SetupEnd,
            int Body, int Back, int Cursor, bool Inclusive, bool Down);

        // The only two backward edges are the queue test and the counted
        // loop. Bind locals from their actual uses, not names or positions.
        LevelLoop ReadLevels(string node)
        {
            if (code is not [.., { LoadsLocal: true } queue, { Code: Callvirt } count,
                { Code: Ldc_i4_0 }, { Code: Bgt or Bgt_s } outer, { LoadsLocal: true } result, { Code: Ret }] ||
                code.Where(x => x.Code.IsBranch() && x.Target <= x.Pc).ToArray() is not [var inner, var last] ||
                last != outer || queue.Local == result.Local) throw Bad(0);
            Framework(count, QueueType + "::get_Count()Int32", node);
            int top = code.FindIndex(x => x.Pc == outer.Target);
            int body = code.FindIndex(x => x.Pc == inner.Target);
            int back = code.IndexOf(inner), testAt = code.Count - 6;
            if (top < 1 || body <= top + 1 || back < body + 5 || back >= testAt ||
                code[top - 1].Code is not (Br or Br_s) || code[top - 1].Target != queue.Pc ||
                code[body] is not { LoadsLocal: true } load || load.Local != queue.Local ||
                code[body + 1].Code != Callvirt) throw Bad(0);
            Framework(code[body + 1], QueueType + "::Dequeue()!0", node);
            // Entry can branch directly to the first queue test. Once
            // inside the level, no forward edge may skip the inner test.
            for (int j = 0; j < top; j++)
                if (code[j].Code.IsBranch() && code[j].Target >= outer.Target && code[j].Target != queue.Pc)
                    throw Bad(j);
            bool inclusive = inner.Code is Bne_un or Bne_un_s;
            bool down = inner.Code is Bgt or Bgt_s;
            int setupEnd = body - (inclusive ? 3 : 1);
            int testStart = back - (inclusive ? 4 : 2);
            if (setupEnd <= top || testStart <= body + 1 || !code[testStart].LoadsLocal ||
                code.Skip(top).Take(setupEnd - top).Any(x => x.Code.IsBranch())) throw Bad(top);
            int cursor = code[testStart].Local;
            if (inclusive)
            {
                // F# tests end >= start before entry and i != end+1
                // after the increment. The addition runs through FoldPaths.
                if (code[setupEnd] is not { LoadsLocal: true } bound ||
                    code[setupEnd + 1] is not { LoadsLocal: true } start || start.Local != cursor ||
                    code[body - 1].Code is not (Blt or Blt_s) || code[body - 1].Target != code[back + 1].Pc ||
                    code[testStart + 1] is not { LoadsLocal: true } end || end.Local != bound.Local ||
                    code[back - 2].Code != Ldc_i4_1 || code[back - 1].Code != Add) throw Bad(body - 1);
            }
            else if (code[body - 1].Code is not (Br or Br_s) || code[body - 1].Target != code[testStart].Pc ||
                !down && inner.Code is not (Blt or Blt_s) ||
                !code[back - 1].LoadsLocal && code[back - 1].Code != Ldc_i4_0) throw Bad(body - 1);
            return new(queue.Local, result.Local, top, testAt, setupEnd, body, back, cursor, inclusive, down);
        }

        const int Emit = -10, Again = -11;
        static readonly Val LevelQueue = new("level queue", 0, null), LevelOutput = new("level output", 0, null);
        static Val Scalar(int n) => Smt.Const(unchecked((uint)n), 32);

        // Run exactly the same blocks during concrete replay and induction.
        // A dequeue is the first operation in the inner body. Only appends
        // are allowed afterwards, so they cannot change the next parent.
        List<Path> LevelBlock(LevelLoop loop, string node, int other, int key,
            Path entry, int from, int to, Val? width = null, TreeCell? cell = null)
        {
            bool prefix = from == 0;
            bool Execute(Path path, Instruction op)
            {
                int at = code.IndexOf(op);
                if (!prefix && op.Argument >= 0 || op.Code is Starg or Starg_s) throw Bad(at);
                if (prefix && at >= loop.Outer) throw Bad(at);
                if (at == loop.Back)
                {
                    var right = path.Pop();
                    var left = path.Pop();
                    if (left.Width != 32 || right.Width != 32) throw Bad(at);
                    var test = loop.Inclusive ? S.Not(Eq(left, right)) :
                        S.Compare(loop.Down ? "bvsgt" : "bvslt", left, right);
                    path.Slots[Again] = S.FromCond(test);
                }
                else if (op.Code == Newobj && prefix)
                {
                    bool queue = ResolveWork(op).Key == QueueType + "::.ctor()Void";
                    Framework(op, queue ? QueueType + "::.ctor()Void" : ListMethods + ".ctor()Void",
                        queue ? node : "Int32");
                    path.Stack.Add(queue ? LevelQueue : LevelOutput);
                }
                else if (op.Code == Box && method.M.TypeName(MetadataTokens.EntityHandle(op.Operand)) == node &&
                    path.Stack.LastOrDefault()?.Width == 64) return true;
                else if (op.Code == Ldfld && cell != null)
                {
                    if (path.Pop() != Id(1)) throw Bad(at);
                    path.Stack.Add(op.Operand == key ? cell.Key : op.Operand == link ? cell.Left :
                        op.Operand == other ? cell.Right : throw Bad(at));
                }
                else if (op.Code == Callvirt)
                {
                    var member = ResolveWork(op).Key;
                    if (member == ListMethods + "Add(!0)Void" && cell != null)
                    {
                        Framework(op, member, "Int32");
                        var value = path.Pop();
                        if (path.Pop() != LevelOutput || value.Width != 32 || !path.Slots.TryAdd(Emit, value)) throw Bad(at);
                    }
                    else
                    {
                        Framework(op, member, node);
                        if (member == QueueType + "::Enqueue(!0)Void" && (prefix || cell != null))
                        {
                            var child = path.Pop();
                            if (path.Pop() != LevelQueue || child.Width != 64 || cell != null && child == Id(1)) throw Bad(at);
                            path.Pending = path.Pending.Push(child);
                        }
                        else if (member == QueueType + "::get_Count()Int32" && width != null && path.Pop() == LevelQueue)
                            path.Stack.Add(width);
                        else if (at == loop.Body + 1 && path.Pop() == LevelQueue) path.Stack.Add(Id(1));
                        else throw Bad(at);
                    }
                }
                else return false;
                return true;
            }
            var paths = FoldPaths(entry, null, node, other, null, 32, true, from, to, false, Execute);
            foreach (var path in paths)
                if (path.Get(loop.Queue) != LevelQueue) throw Bad(from);
            return paths;
        }

        Cond Enters(LevelLoop loop, Path path)
        {
            var cursor = path.Get(loop.Cursor);
            var operand = code[loop.Inclusive ? loop.SetupEnd : loop.Back - 1];
            var limit = operand.LoadsLocal ? path.Get(operand.Local) : Scalar(0);
            if (cursor.Width != 32 || limit.Width != 32) throw Bad(loop.SetupEnd);
            return S.Compare(loop.Inclusive ? "bvsle" : loop.Down ? "bvsgt" : "bvslt", cursor, limit);
        }

        public void VerifyLevels(LevelQuery query, int other, int key, string node)
        {
            treeQuery = booleanQuery = true;
            var loop = ReadLevels(node);
            if ((ulong)query.Limit > MaxArrayLength || proof.nativeWidth == 16 || proof.nativeWidth == 32 &&
                (ulong)query.Limit > StorageLimits.GrowthCount(8, MaxArrayLength))
                throw new Unsupported("cannot bound storage for the queue and level results");
            bool select = query.Winner == null;
            Val zero = Scalar(0), one = Scalar(1), limit = Scalar(query.Limit);
            Val low = Scalar(query.Low), high = Scalar(query.High);
            Val Add32(Val a, Val b) => S.Binary("bvadd", a, b);
            Val Sub32(Val a, Val b) => S.Binary("bvsub", a, b);
            Cond Range(Val x, Val lo, Val hi) => S.And(S.Compare("bvsle", lo, x), S.Compare("bvsle", x, hi));
            // A bound on every prefix also makes the reference's LINQ Sum
            // safe. Keep this separate from the implementation's additions.
            long min = Math.Min(query.Low, (long)query.Low * query.Limit);
            long max = Math.Max(query.High, (long)query.High * query.Limit);
            if (!select && (min < int.MinValue || max > int.MaxValue))
                throw new Unsupported("tree level total can exceed Int32");
            // The reference prefix before a pop contains at most limit - 1
            // keys. Check exact equality to its next sum at each step. This
            // avoids a symbolic multiplication by the loop index.
            Cond Prefix(Val sum) => Range(sum, Scalar((int)(min - query.Low)), Scalar((int)(max - query.High)));
            Cond Total(Val sum) => Range(sum, Scalar((int)min), Scalar((int)max));
            Path Start(Val input)
            {
                var entry = new Path(Cond.True, new(S, _ => Nil)) { Slots = { [Input] = input } };
                if (LevelBlock(loop, node, other, key, entry, 0, loop.Test) is not [var initial] ||
                    initial.Guard.K != true || !initial.Pending.SequenceEqual(input == Nil ? [] : new[] { input }) ||
                    select && (initial.Get(loop.Result) != LevelOutput || initial.Slots.Count != 3))
                    throw new Unsupported("expected a fresh queue containing just the non-null root");
                // Drop the argument. Later blocks can only use the collections and scalar locals.
                initial.Pending = ImmutableStack<Val>.Empty;
                initial.Slots.Remove(Input);
                return initial;
            }
            if (!query.Nonempty) Start(Nil);
            var begin = Start(Id(1));
            if (code.Take(loop.Outer).Count(x => x.Code == Newobj) != (select ? 2 : 1))
                throw new Unsupported("expected one allocation per traversal collection");
            var initial = new Dictionary<int, Val>(begin.Slots);
            int level = -1, best = -1, sum = -1;
            var setup = code.Skip(loop.Outer).Take(loop.SetupEnd - loop.Outer)
                .Where(x => x.StoresLocal).Select(x => x.Local).ToHashSet();
            var modified = code.Skip(loop.Body).Take(loop.Back - loop.Body).Where(x => x.StoresLocal)
                .Select(x => x.Local).ToHashSet();
            if (!select)
            {
                var carried = initial.Keys.Where(i => i != loop.Queue && i != loop.Result).ToArray();
                if (carried.Where(setup.Contains).ToArray() is not [var depth] ||
                    carried.Where(i => i != depth).ToArray() is not [var score] ||
                    setup.Where(i => i != loop.Cursor && modified.Contains(i)).ToArray() is not [var accumulator] ||
                    initial[depth].K != 0 || initial[loop.Result].K != 0 || initial[score].Width is not (32 or 64))
                    throw new Unsupported("expected an initially zero level and index and a running score");
                level = depth;
                best = score;
                sum = accumulator;
            }
            if (initial.Keys.Any(modified.Contains) || setup.Any(i => initial.ContainsKey(i) && i != level) ||
                modified.Any(i => setup.Contains(i) && i != loop.Cursor && i != sum) || !setup.Contains(loop.Cursor))
                throw new Unsupported("a level traversal changes a saved loop bound");

            List<Path> BeginRow(Path path, Val width) =>
                LevelBlock(loop, node, other, key, path, loop.Outer, loop.SetupEnd, width);
            List<Path> Visit(Path path, TreeCell cell) =>
                LevelBlock(loop, node, other, key, path, loop.Body, loop.Back + 1, cell: cell);
            List<Path> EndRow(Path path) =>
                LevelBlock(loop, node, other, key, path, loop.Back + 1, loop.Test);

            ReplayLevels(query, loop, begin, BeginRow, Visit, EndRow);
            if (failed) return;
            example = null;
            var width = S.Fresh("level_width", 32);
            var index = S.Fresh("processed_parents", 32);
            var value = S.Fresh("parent_key", 32);
            // LINQ Sum is still checked in Int32. The implementation may
            // use wider signed accumulators for the same bounded values.
            int bits = select ? 32 : initial[best].Width;
            Val Score(Val x) => S.Resize(x, bits, true);
            var total = S.Fresh("level_total", 32);
            var partial = S.Fresh("partial_total", 32);
            var completed = S.Fresh("completed_levels", 32);
            var highest = S.Fresh("winning_score", 32);
            var answer = S.Fresh("winning_index", 32);
            var first = Eq(completed, zero);
            var allowed = S.And(Le(one, width), Le(width, limit));
            allowed = S.And(allowed, Le(completed, Sub32(limit, width)));
            proof._bodyPaths.Add(S.And(first, Eq(width, one)));
            begin.Guard = allowed;
            if (!select)
            {
                begin.Guard = S.And(allowed, S.Or(first, S.And(Total(highest),
                    S.And(Le(one, answer), Le(answer, completed)))));
                begin.Slots[level] = completed;
                begin.Slots[best] = S.Ite(first, initial[best], Score(highest));
                begin.Slots[loop.Result] = S.Ite(first, zero, answer);
            }
            foreach (var ready in BeginRow(begin, width))
            {
                Check(ready.Guard, Enters(loop, ready), loop.Outer, "skips a nonempty level");
                if (!select) Check(ready.Guard, Eq(ready.Get(sum), Score(zero)), loop.Outer, "nonzero initial total");
                Val Position(Val i) => loop.Down ? Sub32(ready.Get(loop.Cursor), i) : Add32(ready.Get(loop.Cursor), i);
                var next = Add32(index, one);
                var more = Lt(next, width);
                var guard = S.And(ready.Guard, S.And(Lt(index, width), Range(value, low, high)));
                if (!select) guard = S.And(guard, Prefix(partial));

                // The queue consists of the unprocessed suffix followed by
                // children of the processed prefix. Each pop consumes the
                // next parent. Check all four possible families, including
                // the empty one. This also decreases the number of unvisited
                // nodes by one independently of the number of enqueues.
                for (uint mask = 0; mask < 4; mask++)
                {
                    var cell = new TreeCell(value, (mask & 1) == 0 ? Nil : Id(2), (mask & 2) == 0 ? Nil : Id(3));
                    var iteration = ready.Copy(guard);
                    iteration.Slots[loop.Cursor] = Position(index);
                    if (!select) iteration.Slots[sum] = Score(partial);
                    foreach (var step in Visit(iteration, cell))
                    {
                        var expected = new[] { cell.Left, cell.Right }.Where(x => x != Nil);
                        if (!step.Pending.Reverse().SequenceEqual(expected))
                            throw new Unsupported("cannot establish the child sequence of the next level");
                        Check(step.Guard, Eq(step.Get(loop.Cursor), Position(next)), loop.Back, "wrong level cursor");
                        Check(step.Guard, Eq(step.Get(Again), S.FromCond(more)), loop.Back, "wrong level boundary");
                        if (select)
                        {
                            var chosen = query.Map == RowOperation.First ? Eq(index, zero) : Eq(next, width);
                            bool emitted = step.Slots.TryGetValue(Emit, out var actual);
                            Check(step.Guard, emitted ? S.And(chosen, Eq(actual!, value)) : S.Not(chosen),
                                loop.Body, "wrong level projection");
                        }
                        else
                        {
                            if (step.Slots.ContainsKey(Emit)) throw Bad(loop.Body);
                            var updated = step.Get(sum);
                            Check(step.Guard, Eq(updated, Score(Add32(partial, value))),
                                loop.Body, "wrong prefix total");
                        }
                    }
                }
                // On exit exactly width parents have been consumed. Forget
                // iteration temporaries before checking the outer transition.
                var exit = ready.Copy(select ? ready.Guard : S.And(ready.Guard, Total(total)));
                exit.Slots[loop.Cursor] = Position(width);
                if (!select) exit.Slots[sum] = Score(total);
                foreach (var done in EndRow(exit))
                {
                    if (select)
                    {
                        if (done.Get(loop.Result) != LevelOutput) throw Bad(loop.Test);
                        continue;
                    }
                    var replace = S.Or(first, S.Compare(query.Winner == RowOperation.Max ? "bvsgt" : "bvslt", total, highest));
                    var nextLevel = Add32(completed, one);
                    Check(done.Guard, Eq(done.Get(level), nextLevel), loop.Test, "wrong level number");
                    Check(done.Guard, Eq(done.Get(best), Score(S.Ite(replace, total, highest))), loop.Test, "wrong extremum");
                    Check(done.Guard, Eq(done.Get(loop.Result), S.Ite(replace, nextLevel, answer)),
                        loop.Test, "wrong first index of the extremum");
                }
            }
        }
    }
}
