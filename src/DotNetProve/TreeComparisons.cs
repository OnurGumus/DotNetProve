using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record TreeComparison(MethodRef Reference, int Limit, bool NoOverflow) : NodeValue;

    // Read the entire spec after IsTree. Both calls must take the original
    // root and the return must compare against the same bounded value.
    NodeFormula? ReadTreeComparison(MethodRef spec, List<Instruction> code, int pos, string node)
    {
        Callee Target(Instruction x) => world.Resolve(spec.M, MetadataTokens.EntityHandle(x.Operand));
        if (code.Skip(pos).ToArray() is not [
            { Argument: 0 }, { Code: ILOpCode.Call } model, { StoresLocal: true } save,
            { LoadsLocal: true } load, var limit, { Code: Conv_i8 }, { Code: Cgt },
            { Code: Ldc_i4_0 }, { Code: Ceq }, { Code: ILOpCode.Call } assume, ..,
            { Argument: 0 }, { Code: ILOpCode.Call or Callvirt } invoke, { Code: Conv_i8 },
            { LoadsLocal: true } expected, { Code: Ceq }, { Code: Ret }]) return null;
        if (save.Local != load.Local || save.Local != expected.Local || IntLiteral(limit) is not int max || max < 0 ||
            Target(assume) is not { HasThis: false, Key: "Prove::Assume(Boolean)Void" } ||
            Target(model) is not { HasThis: false, Def: { } reference, Sig.ParameterTypes: [var type],
                Sig.ReturnType: "Int64" } source || type != node || reference.M != spec.M || !FoldMethod(source))
            throw BadNodeSpec();

        MethodRef? ctor = null;
        if (code.Count == pos + 17 && code[pos + 10].Code == Newobj)
        {
            var create = Target(code[pos + 10]);
            ctor = create.RequireDefinition();
            if (!IsCtor(ctor) || create.Sig.ParameterTypes.Length != 0) throw BadNodeSpec();
        }
        else if (code.Count != pos + 16 || invoke.Code != ILOpCode.Call) throw BadNodeSpec();
        var target = Target(invoke);
        if (target.Def?.M != spec.M || !DirectHelper(target)) throw BadNodeSpec();
        return new(target, ctor, new TreeComparison(reference, max, spec.M.HasAttribute(spec.H, "NoOverflowAttribute")), null, KeyOperation.None);
    }

    bool FoldMethod(Callee call)
    {
        if (!DirectHelper(call) || call.Def is not { } fn) return false;
        var reader = fn.M.R;
        var type = reader.GetTypeDefinition(reader.GetMethodDefinition(fn.H).GetDeclaringType());
        return !type.GetMethods().Any(h => reader.GetString(reader.GetMethodDefinition(h).Name) == ".cctor");
    }

    sealed partial class LinkProgram
    {
        sealed record FoldPart(Val Count, Val Answer) : HeapSummary;

        // Execute one level of either body. The only values substituted for
        // calls are answers for strict children. Scalar helpers are executed
        // with the operands actually passed by the caller.
        Val FoldBody(Path entry, RootCase<FoldPart>? shape, string node, int other, Val? limit, int width, bool noOverflow)
        {
            var paths = FoldPaths(entry, shape, node, other, limit, width, noOverflow, 0, code.Count, true);
            Val result = Smt.Const(0, width);
            foreach (var path in paths)
            {
                if (path.Result!.Width != width) throw Bad(path.ReturnedAt);
                result = S.Ite(path.Guard, path.Result, result);
            }
            return result;
        }

        List<Path> FoldPaths(Path entry, RootCase<FoldPart>? shape, string node, int other, Val? limit,
            int width, bool noOverflow, int start, int end, bool? returns, Func<Path, Instruction, bool>? extend = null)
        {
            treeQuery = booleanQuery = true;
            bool Evaluate(Path st, Instruction x)
            {
                int at = code.IndexOf(x);
                if (extend != null && extend(st, x)) return true;
                if (IntLiteral(x) is int literal) st.Stack.Add(Smt.Const(unchecked((uint)literal), 32));
                else if (x.Code == Ldc_i8) st.Stack.Add(Id(unchecked((ulong)x.RawOperand)));
                else if (x.Code == Conv_i8) st.Stack.Add(S.Resize(st.Pop(), 64, true));
                else if (x.Code == Box && shape != null && method.M.TypeName(MetadataTokens.EntityHandle(x.Operand)) == node)
                    return true; // F# isNull boxes a reference type.
                else if (x.Code == Ldfld && shape != null)
                {
                    var owner = st.Pop();
                    if (owner == Nil)
                    {
                        RequireStep(st, Cond.False, at, "dereferences null");
                        return true;
                    }
                    if (owner != shape.Root) throw Bad(at);
                    st.Stack.Add(x.Operand == link ? shape.Children[0] :
                        x.Operand == other ? shape.Children[1] : throw Bad(at));
                }
                else if (shape != null && SelfCall(x))
                {
                    var child = st.Pop();
                    if (instance) st.Pop(receiver: true);
                    if (shape.Root == Nil || child != Nil && !shape.Parts.ContainsKey(child))
                        throw new Unsupported("a recursive comparison must descend to a child");
                    var answer = child == Nil ? Id(0) : shape.Parts[child].Answer;
                    if (limit != null)
                        RequireStep(st, Le(answer, limit), at, "child outside the comparison bound");
                    st.Stack.Add(S.Resize(answer, width, true));
                }
                else if (x.Code is Clt or Cgt)
                {
                    var b = st.Pop();
                    var a = st.Pop();
                    if (a.Width != b.Width || a.Width is not (32 or 64)) throw Bad(at);
                    st.Stack.Add(S.FromCond(S.Compare(x.Code == Clt ? "bvslt" : "bvsgt", a, b)));
                }
                else if (x.Code is Add or Add_ovf or Sub or Sub_ovf)
                {
                    var b = st.Pop();
                    var a = st.Pop();
                    if (a.Width != b.Width || a.Width is not (32 or 64)) throw Bad(at);
                    string op = x.Code is Add or Add_ovf ? "bvadd" : "bvsub";
                    var result = S.Binary(op, a, b);
                    // A negative addend must decrease the result. A negative
                    // subtrahend must increase it. Wrapping reverses this test.
                    if (noOverflow || x.Code is Add_ovf or Sub_ovf)
                    {
                        var negative = S.Compare("bvslt", b, Smt.Const(0, b.Width));
                        var moved = S.Compare(op == "bvadd" ? "bvslt" : "bvsgt", result, a);
                        RequireStep(st, Eq(S.FromCond(negative), S.FromCond(moved)), at, "overflows in a tree fold");
                    }
                    st.Stack.Add(result);
                }
                else if (x.Code == ILOpCode.Call)
                {
                    var callee = proof.world.Resolve(method.M, MetadataTokens.EntityHandle(x.Operand));
                    var parameters = callee.Sig.ParameterTypes;
                    bool predicate = extend != null && callee.Sig.ReturnType == "Boolean";
                    string scalar = predicate && parameters.Length > 0 ? parameters[0] : callee.Sig.ReturnType;
                    int bits = scalar switch { "Int32" => 32, "Int64" => 64, _ => 0 };
                    if (callee.HasThis || bits == 0 || parameters.Length != 2 && !(extend != null && parameters.Length == 1)
                        || parameters.Any(t => t != scalar)) throw Bad(at);
                    var b = parameters.Length == 2 ? st.Pop() : null;
                    var a = st.Pop();
                    if (a.Width != bits || b != null && b.Width != bits) throw Bad(at);
                    if (callee.Key is "System.Math::Max(Int32,Int32)Int32" or "System.Math::Max(Int64,Int64)Int64"
                        or "System.Math::Min(Int32,Int32)Int32" or "System.Math::Min(Int64,Int64)Int64")
                    {
                        if (b == null) throw Bad(at);
                        proof.RequireFrameworkMember(callee);
                        string op = callee.Key.StartsWith("System.Math::Max", StringComparison.Ordinal) ? "bvsgt" : "bvslt";
                        st.Stack.Add(S.Ite(S.Compare(op, a, b), a, b));
                    }
                    else
                    {
                        if (shape == null && extend == null || callee.Def is not { } fn || fn.M != method.M || !proof.FoldMethod(callee))
                            throw Bad(at);
                        var helper = new LinkProgram(proof, fn, proof.NodeBody(fn), link, false) { example = example };
                        var call = new Path(st.Guard, st.Heap) { Slots = { [Input] = a } };
                        if (b != null) call.Slots[Second] = b;
                        st.Stack.Add(helper.FoldBody(call, null, node, other, null, predicate ? 32 : a.Width, noOverflow));
                        failed |= helper.failed;
                    }
                }
                else return false;
                return true;
            }

            return Run(entry, start, end, returns, Evaluate);
        }

        public void VerifyTreeComparison(TreeComparison comparison, int other, string node)
        {
            treeQuery = booleanQuery = true;
            var model = new LinkProgram(proof, comparison.Reference, proof.NodeBody(comparison.Reference), link, false);
            var limit = Id((uint)comparison.Limit);
            // Every distinct node has at least two reference slots. Even
            // on a 64-bit target the sum of two such counts fits in Int64.
            var maxNodes = Id(1UL << 61);
            FoldPart Step(RootCase<FoldPart> shape)
            {
                var count = shape.Root == Nil ? Id(0) : Id(1);
                foreach (var part in shape.Parts.Values) count = S.Binary("bvadd", count, part.Count);
                Cond guard = S.And(shape.Guard, Le(count, maxNodes));
                Path Entry(Cond path) => new(path, new(S, _ => Nil)) { Slots = { [Input] = shape.Root } };
                model.example = example;
                var answer = model.FoldBody(Entry(guard), shape, node, other, null, 64, comparison.NoOverflow);
                if (model.failed)
                {
                    failed = true;
                    return new(count, answer);
                }
                // Prove the reference range independently of the spec's
                // bound, including zero on null. The bound is used only
                // for the implementation and must hold at every descent.
                if (example == null)
                    Check(guard, Le(answer, count), 0, "reference exceeds subtree size");
                else if (answer.K == null || answer.K > count.K || shape.Parts.Values.Any(p => p.Answer.K > limit.K))
                    throw new Unsupported("inconclusive concrete tree comparison");
                Cond allowed = S.And(guard, Le(answer, limit));
                if (example == null) proof._bodyPaths.Add(allowed);
                if (allowed.K != false)
                {
                    var actual = FoldBody(Entry(allowed), shape, node, other, limit, 32, comparison.NoOverflow);
                    if (example != null && !failed && actual.K == null)
                        throw new Unsupported("inconclusive concrete tree comparison");
                    string reason = "wrong recursive result";
                    if (example != null && !failed)
                        reason += $" (expected {answer.K}, returned {unchecked((int)actual.K!.Value)})";
                    Check(allowed, Eq(S.Resize(actual, 64, true), answer), 0, reason);
                }
                return new(count, answer);
            }

            FoldPart Sample(SampleTree? tree)
            {
                var parts = new Dictionary<Val, FoldPart>();
                Val Child(SampleTree? t, ulong id)
                {
                    if (t == null || failed) return Nil;
                    parts.Add(Id(id), Sample(t));
                    return Id(id);
                }
                var a = Child(tree?.Left, 2);
                var b = Child(tree?.Right, 3);
                if (failed) return new(Id(0), Id(0));
                static string Show(SampleTree? t) => t == null ? "_" : $"{t.Value},{Show(t.Left)},{Show(t.Right)}";
                example = $"preorder [{Show(tree)}]";
                return Step(new(tree == null ? Nil : Id(1), [a, b], parts, Cond.True));
            }
            for (int size = 0; size <= Math.Min(4, comparison.Limit) && !failed; size++)
                foreach (var tree in Shapes(0, size)) Sample(tree);
            if (failed) return;
            example = null;
            FoldPart Unknown(string name) => new(S.Fresh(name + "_nodes", 64), S.Fresh(name + "_answer", 64));
            foreach (var shape in Unfold<FoldPart>([Unknown("left"), Unknown("right")], (_, p) =>
                S.And(Lt(Id(0), p.Count), S.And(Le(p.Count, maxNodes), Le(p.Answer, p.Count)))))
                Step(shape);
        }
    }
}
