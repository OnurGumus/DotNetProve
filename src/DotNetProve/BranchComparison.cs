using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        sealed record BranchInput(string Node, int Other, int Key, Val Parameter, Val Before, TreeCell Cell);
        delegate Val BranchCall(Path path, Val child, Val parameter, Val before, Val? appended);
        delegate Val CountItems(Path path, Filter predicate, Val end, Val parameter);

        // Both representations execute the compiled visitor. The recursive
        // call transfers the actual arguments and the current table to the
        // child. A null input must return zero before any read or write.
        Path VisitBranch(BranchVisitor? visitor, BranchInput args, Path entry, MapAccess access,
            BranchCall descend, CountItems? count = null)
        {
            bool model = visitor == null, capture = visitor?.MapField > 0;
            int root = model || capture ? 0 : 2;
            if (code.Count < 5 || code[0].Argument != root) throw Bad(0);
            int i = 1;
            if (code[i].Code == Box && method.M.TypeName(MetadataTokens.EntityHandle(code[i].Operand)) == args.Node) i++;
            if (code.Count <= i + 3 || code[i].Code is not (Brtrue or Brtrue_s) || code[i].Target != code[i + 3].Pc ||
                code[i + 1].Code != Ldc_i4_0 || code[i + 2].Code != Ret) throw Bad(0);
            Val[] inputs = model ? [Id(1), args.Parameter, args.Before, History] :
                capture ? [Id(1), args.Before, CaptureArg] : [args.Parameter, MapArg, Id(1), args.Before];
            for (int j = 0; j < inputs.Length; j++) entry.Slots[Input - j] = inputs[j];
            Val? appended = null;
            bool Execute(Path path, Instruction op)
            {
                int at = code.IndexOf(op);
                if (op.Code == Ldfld)
                {
                    var owner = path.Pop();
                    if (capture && owner == CaptureArg)
                        path.Stack.Add(op.Operand == visitor!.TargetField ? args.Parameter :
                            op.Operand == visitor.MapField ? MapArg : throw Bad(at));
                    else if (owner == Id(1))
                        path.Stack.Add(op.Operand == link ? args.Cell.Left : op.Operand == args.Other ? args.Cell.Right :
                            op.Operand == args.Key ? args.Cell.Key : throw Bad(at));
                    else throw Bad(at);
                }
                else if (op.Code == ILOpCode.Call && SelfCall(op))
                {
                    if (model && (path.Pop() != Extended || appended == null) || capture && path.Pop() != CaptureArg)
                        throw Bad(at);
                    var before = path.Pop();
                    var parameter = model ? path.Pop() : args.Parameter;
                    var child = path.Pop();
                    if (!model && !capture)
                    {
                        if (path.Pop() != MapArg) throw Bad(at);
                        parameter = path.Pop();
                    }
                    if (child != args.Cell.Left && child != args.Cell.Right || before.Width != 64 || parameter.Width != 32)
                        throw Bad(at);
                    path.Stack.Add(descend(path, child, parameter, before, appended));
                }
                else if (!model) return Access(path, op, access);
                else if (op.Code != ILOpCode.Call) return false;
                else if (ResolveWork(op) is { HasThis: false, MethodArgs: ["Int64"],
                    Key: Linq + "Append(" + LinqSource + ",!!0)" + LinqSource + "`1" } append && proof.EnumerableMember(append))
                {
                    if (appended != null || path.Pop() is not { Width: 64 } value || path.Pop() != History) throw Bad(at);
                    appended = value;
                    path.Stack.Add(Extended);
                }
                else
                {
                    var fn = SequenceHelper(op, "Int32", HistoryType, "Int64", "Int32");
                    var parameter = path.Pop();
                    var end = path.Pop();
                    if (parameter.Width != 32 || end.Width != 64 || path.Pop() != History) throw Bad(at);
                    path.Stack.Add(count!(path, fn.ReadFilter(), end, parameter));
                }
                return true;
            }
            return BranchBlock(entry, i + 3, true, Execute);
        }

        public void VerifyBranchComparison(BranchComparison spec, int other, string node)
        {
            if (proof.nativeWidth == 16) throw new Unsupported("branch dictionaries require 32 or 64 bits");
            treeQuery = booleanQuery = true;
            VerifySize(spec.Size, other, node);
            var m = method.M;
            var td = m.R.GetTypeDefinition(proof.world.Types[node]!.Value.H);
            if (td.GetFields().Where(h => !m.R.GetFieldDefinition(h).Attributes.HasFlag(FieldAttributes.Static) &&
                m.R.GetFieldDefinition(h).DecodeSignature(new TypeText(m), null) == "Int32").ToArray() is not [var field])
                throw new Unsupported("expected one integer field in a branch fold");
            int key = MetadataTokens.GetToken(field);
            var visitor = ReadBranchVisitor(node);
            var actual = visitor.Program;
            var model = new LinkProgram(proof, spec.Reference, proof.NodeBody(spec.Reference), link, false);
            proof._bodyPaths.Add(Cond.True);
            if (ReplayBranches(spec.Limit, visitor, model, node, other, key)) return;

            // A history contains the initial zero and one item per ancestor.
            // At most N items can match at any non-null node. Thus a subtree
            // of n nodes contributes at most n*N. Round N up to a power
            // of two for cheap bit-vector scaling when the product fits.
            int scale = 1;
            while (scale < spec.Limit) scale *= 2;
            if (scale > int.MaxValue / spec.Limit) scale = spec.Limit;
            Val limit = Scalar(spec.Limit), depth = S.Fresh("depth", 32);
            Val Add(Val a, Val b) => S.Binary("bvadd", a, b);
            Val Bound(Val size) => S.Binary("bvmul", size, Scalar(scale));
            Val Radius(Val d) => S.Binary("bvmul", S.Resize(d, 64, false), Id(1UL << 31));
            Cond Within(Val value, Val radius) => S.And(S.Compare("bvsle", S.Binary("bvsub", Nil, radius), value),
                S.Compare("bvsle", value, radius));
            var length = Add(depth, Scalar(1));
            Val leftSize = S.Fresh("left_size", 32), rightSize = S.Fresh("right_size", 32);
            Val size = Add(Scalar(1), Add(leftSize, rightSize));
            var before = S.Fresh("before", 64);
            var parameter = S.Fresh("parameter", 32);
            var cell = new TreeCell(S.Fresh("key", 32), Id(2), Id(3));
            var args = new BranchInput(node, other, key, parameter, before, cell);
            // Child sizes include zero. The checked null guard returns
            // zero and leaves the table intact. No other branch may inspect
            // child presence. For each child, depth+1+childSize <= limit.
            var guard = S.And(S.And(Le(leftSize, limit), Le(rightSize, limit)),
                S.And(Le(depth, limit), S.And(Le(Add(depth, size), limit), Within(before, Radius(depth)))));
            var left = S.Fresh("left_result", 32);
            var right = S.Fresh("right_result", 32);
            guard = S.And(guard, S.And(Le(left, Bound(leftSize)), Le(right, Bound(rightSize))));

            // A bounded but otherwise arbitrary function gives the incoming
            // multiplicity at every key. Equal keys must have equal counts.
            S.Defs.Append("(declare-fun branch_count ((_ BitVec 64)) (_ BitVec 32))\n");
            Val Frequency(Val k)
            {
                var value = S.Name($"(branch_count {k.Smt})", 32);
                return S.Ite(Le(value, length), value, Scalar(0));
            }
            var initial = new HeapField(S, Frequency);
            var probe = S.Fresh("observed_key", 64);
            var start = S.Fresh("history_item", 64);
            guard = S.And(guard, Within(start, Radius(limit)));
            var access = new MapAccess();
            var calls = new Dictionary<Val, (Val Parameter, Val Before, HeapField Table)>();
            var result = actual.VisitBranch(visitor, args, new(guard, initial), access, (path, child, arg, next, _) =>
            {
                if (!calls.TryAdd(child, (arg, next, path.Heap))) throw new Unsupported("duplicate child visit");
                return child == cell.Left ? left : right;
            });
            if (access.Lookup == null || calls.Count != 2) throw new Unsupported("missing child visit or lookup");
            var seen = new HashSet<Val>();
            int filters = 0;
            var expected = model.VisitBranch(null, args, new(result.Guard, initial), new(), (path, child, arg, next, appended) =>
            {
                if (!seen.Add(child)) throw new Unsupported("duplicate reference visit");
                var call = calls[child];
                Check(path.Guard, Eq(arg, call.Parameter), 0, "different child parameters");
                Check(path.Guard, Eq(next, call.Before), 0, "different child accumulators");
                Check(path.Guard, Within(next, Radius(length)), 0, "child accumulator outside its depth bound");
                Check(path.Guard, Within(appended!, Radius(limit)), 0, "unbounded history item");
                var extended = Add(Frequency(probe), S.FromCond(Eq(probe, appended!)));
                Check(path.Guard, Eq(call.Table.Read(probe), extended), 0, "wrong child frequencies");
                return child == cell.Left ? left : right;
            }, (path, filter, end, arg) =>
            {
                filters++;
                var matches = model.EvaluateFilter(filter, path, start, end, arg);
                // Pointwise equivalence lifts to counts even with repeats.
                Check(path.Guard, Eq(matches, S.FromCond(Eq(start, access.Lookup))), 0, "different filter and lookup");
                return Frequency(access.Lookup);
            });
            if (seen.Count != 2 || filters != 1) throw new Unsupported("expected one count and both child contributions");
            Check(expected.Guard, Le(expected.Result!, Bound(size)), 0, "unbounded recursive result");
            Check(expected.Guard, Eq(result.Result!, expected.Result!), 0, "different recursive results");
            Check(expected.Guard, Eq(result.Heap.Read(probe), Frequency(probe)), 0, "dictionary not restored");
        }
    }
}
