using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // The loop starts with equal lengths and an equal prefix of length
        // zero. Cut at the increment and execute the test and body together
        // for an arbitrary equal prefix. The sole back edge must extend it.
        void VerifySequenceEqual(int limit, bool replay)
        {
            if (code is not [{ Argument: 0 }, { Code: Ldlen }, { Code: Conv_i4 },
                { Argument: 1 }, { Code: Ldlen }, { Code: Conv_i4 }, { Code: Beq or Beq_s } equal,
                { Code: Ldc_i4_0 }, { Code: Ret }, { Code: Ldc_i4_0 } zero, { StoresLocal: true } save,
                { Code: Br or Br_s } enter, ..] || equal.Target != zero.Pc) throw Bad(0);
            if (code.Where(x => x.Code.IsBranch() && x.Target <= x.Pc).ToArray() is not [var back])
                throw Bad(0);
            treeQuery = booleanQuery = true;
            header = code.FindIndex(x => x.Pc == back.Target);
            condition = code.IndexOf(back);
            test = code.FindIndex(x => x.Pc == enter.Target);
            if (header != 12 || test <= header || test > condition) throw Bad(0);
            // Both compilers place i++ just before the test. C# places the
            // comparison before i++, F# places it inside the loop guard.
            if (code.Skip(header).Take(test - header).ToArray() is not [.., { LoadsLocal: true } read,
                { Code: Ldc_i4_1 }, { Code: Add or Add_ovf }, { StoresLocal: true } write] ||
                read.Local != save.Local || write.Local != save.Local) throw Bad(header);
            int increment = test - 4;
            var n = S.Fresh("length", 32);
            var i = S.Fresh("prefix", 32);
            var a = S.Fresh("first_entry", 32);
            var b = S.Fresh("second_entry", 32);
            var within = Lt(i, n);
            var more = S.And(within, Eq(a, b));
            var guard = S.And(Le(i, n), Le(n, Smt.Const((ulong)limit, 32)));
            var start = PairFrame(Id(1), Id(2), new(S, _ => Nil), guard);
            start.Slots[save.Local] = i;

            // A counterexample to a projection can only be replayed with
            // SequenceEqual after proving the actual comparator equivalent.
            void Require(Cond path, Cond property, int at, string reason)
            {
                if (replay && proof.Feasible(S.And(path, S.Not(property)))) throw new Unsupported(reason);
                Check(path, property, at, reason);
            }
            bool Execute(Path path, Instruction op)
            {
                if (op.Argument >= 0)
                {
                    int pc = code.IndexOf(op);
                    if (pc + 1 >= code.Count || code[pc + 1].Code != Ldlen &&
                        (pc + 2 >= code.Count || !code[pc + 1].LoadsLocal || code[pc + 2].Code != Ldelem_i4))
                        throw Bad(pc);
                    return false;
                }
                if (op.Code == Ldlen)
                {
                    if (path.Pop() is not { Width: 64, K: 1 or 2 }) throw Bad(test);
                    path.Stack.Add(n);
                }
                else if (op.Code == Conv_i4 && path.Stack.LastOrDefault()?.Width == 32) { }
                else if (op.Code == Ldelem_i4)
                {
                    if (path.Pop() != i || path.Pop() is not { Width: 64, K: 1 or 2 } array) throw Bad(test);
                    Require(path.Guard, within, code.IndexOf(op), "index outside the equal-length inputs");
                    path.Stack.Add(array.K == 1 ? a : b);
                }
                else if (op.StoresLocal || op.Code is Starg or Starg_s) throw Bad(test);
                else return false;
                return true;
            }

            // Direct the original branch into the first instruction of
            // the body, stopping immediately before the checked increment.
            var paths = Run(start, test, code.Count, null, Execute, increment);
            foreach (var path in paths)
            {
                if (path.Result == null)
                    Require(path.Guard, more, increment, "advanced past a mismatch or the end");
                else
                {
                    if (path.Result.Width != 32) throw Bad(path.ReturnedAt);
                    Require(path.Guard, S.And(S.Not(more), Eq(path.Result, S.FromCond(Eq(i, n)))),
                        path.ReturnedAt, "wrong sequence equality result");
                }
            }
        }
    }
}
