using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string AcyclicMarker = "Prove::Acyclic(!!0,String)Boolean`1";
    const string NodesMarker = "Prove::Nodes(!!0)" + LinqSource + "`1";
    const string SameNodesMarker = "Prove::SameNodes(!!0," + LinqSource + ")Boolean`1";
    const string DisjointMarker = "Prove::Disjoint(!!0,!!0)Boolean`1";
    const string SortedMarker = "Prove::Sorted(!!0,String)Boolean`1";
    const string SameNodeSetMarker = "Prove::SameNodeSet(!!0," + LinqSource + ")Boolean`1";

    const string ChildCollectionMarker = "Prove::IsTree(!!0,String)Boolean`1";
    const string TreeMarker = "Prove::IsTree(!!0,String,String)Boolean`1";
    const int MaxTreeLinks = 8;
    const string ManyTreeMarker = "Prove::IsTree(!!0,String,String,String[])Boolean`1";
    const string OrderMarker = "Prove::PermutedChildren(!!0," + TreeImage + ",ChildOrder)Boolean`1";
    const string PermutationMarker = "Prove::PermutedChildren(!!0," + TreeImage + ",String[])Boolean`1";
    const string InOrderMarker = "Prove::StrictlyIncreasingInOrder(!!0,String)Boolean`1";
    const string TreeKeysMarker = "Prove::TreeKeys(!!0,String)" + HashSetType + "<Int32>`1";
    const string TreeImage = "Prove/TreeImage`1<!!0>";
    const string DisjointTreesMarker = "Prove::DisjointTrees(!!0,!!0)Boolean`1";
    const string ChildSlotMarker = "Prove::HasChildSlot(!!0,Int32)Boolean`1";
    const string InsertSlotMarker = "Prove::CanInsertChild(!!0,Int32)Boolean`1";
    const string ChildInsertedMarker = "Prove::ChildInserted(!!0," + TreeImage + ",Int32,!!0)Boolean`1";
    const string ChildReplacedMarker = "Prove::ChildReplaced(!!0," + TreeImage + ",Int32,!!0)Boolean`1";
    const string ChildRemovedMarker = "Prove::ChildRemoved(!!0," + TreeImage + ",Int32)Boolean`1";
    const string RecursiveRemovalMarker = "Prove::ChildRemovedAtEveryNode(!!0," + TreeImage + ",Int32)Boolean`1";
    const string ForestMarker = "Prove::IsForest(!!0,!!0,String)Boolean`1";
    const string MoveSlotMarker = "Prove::CanMoveChild(!!0,Int32,!!0,Int32)Boolean`1";
    const string ForestNodesMarker = "Prove::ForestNodes(!!0,!!0)" + TreeImage + "`1";
    const string ChildMovedMarker = "Prove::ChildMoved(!!0,Int32,!!0,Int32," + TreeImage + ")Boolean`1";
    enum ChildEdit { None, Insert, Remove, Replace, RemoveEverywhere, Move }
    const string TreeNodesMarker = "Prove::TreeNodes(!!0)" + TreeImage + "`1";
    const string MirrorMarker = "Prove::Mirrored(!!0," + TreeImage + ")Boolean`1";
    const string SameTreeMarker = "Prove::SameTree(!!0," + TreeImage + ")Boolean`1";

    // An initial shape marker can constrain the input or be the Boolean
    // being tested. Validate the whole spec and the actual call. Never pass
    // abstract references into the flat memory model or vice versa.
    bool TryNodeSpec(MethodRef spec, string node, string? secondType, int arity, bool standalone)
    {
        bool postorder = arity == 3 && secondType == node;
        bool moving = arity == 4, addedChild = arity == 3 && !postorder;
        var m = spec.M;
        var md = m.R.GetMethodDefinition(spec.H);
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        if (arity == 2 && node == "Int32" && secondType == "Int32[][]")
            return TryEdgeListSpec(spec, standalone, body);
        if (arity == 2 && node == "Char[][]" && secondType == "Int32[]")
            return TryDistanceSpec(spec, node, standalone, body);
        if (arity == 1 && node == "Int32[][]" &&
            (TryDistanceSpec(spec, node, standalone, body) || TryIntervalSpec(spec, standalone, body)))
            return true;
        if (arity == 1 && node is AdjacencyLists or "Int32[][]" && TryGraphSpec(spec, node, standalone, body))
            return true;
        var il = body.GetILReader();
        // Optimized C# may allocate a display class before the first
        // marker. Recognize only the two initialization sequences whose
        // field and constructor are checked by ReadCapture below.
        int start = 0;
        if (il.RemainingBytes >= 17 && il.ReadByte() == (byte)Newobj && !moving && !addedChild)
        {
            il.Offset = 5;
            if (il.ReadByte() != (byte)Stloc_0) return false;
            start = 2;
            if (secondType == "Int32")
            {
                if (il.RemainingBytes < 18 || il.ReadByte() != (byte)Ldloc_0 ||
                    il.ReadByte() != (byte)Ldarg_1 || il.ReadByte() != (byte)Stfld) return false;
                il.ReadInt32();
                start = 5;
            }
            else if (secondType != null) return false;
        }
        else il.Offset = 0;
        if (il.RemainingBytes < 11 || il.ReadByte() != (byte)Ldarg_0 ||
            moving && il.ReadByte() != (byte)Ldarg_2 || il.ReadByte() != (byte)Ldstr)
            return false;
        string link = m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(il.ReadInt32())));
        string? right = null;
        byte opCode = il.ReadByte();
        if (opCode == (byte)Ldstr && il.RemainingBytes >= 9)
        {
            right = m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(il.ReadInt32())));
            opCode = il.ReadByte();
        }
        if ((moving || start == 2) && right != null) return false;
        bool tree = right != null;
        bool hasIndexOrKey = secondType == "Int32";
        if (postorder && (!tree || start != 0)) return false;
        bool pair = secondType != null && !hasIndexOrKey && !postorder;
        if (addedChild && tree) return false;
        string marker = tree ? TreeMarker : AcyclicMarker;
        bool many = tree && opCode is >= (byte)Ldc_i4_1 and <= (byte)Ldc_i4_8 &&
            il.RemainingBytes >= 5 && il.ReadByte() == (byte)Newarr;
        bool collection = false;
        if (!many)
        {
            if (opCode != (byte)ILOpCode.Call) return false;
            var actual = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32())).Key;
            if (start == 0 && !tree && !pair && actual == (moving ? ForestMarker : ChildCollectionMarker))
            {
                collection = tree = true;
                marker = actual;
            }
            else if (actual != marker || hasIndexOrKey && !tree && start == 0) return false;
        }
        bool editing = collection && hasIndexOrKey;
        bool keyed = tree && !collection && hasIndexOrKey;
        var code = NodeBody(spec);
        if (many)
        {
            // Do not claim an unrelated call with a params array. Each
            // inline name emits dup, index, string literal, stelem.ref.
            int at = 5 + 4 * (opCode - (byte)Ldc_i4_0);
            if (at >= code.Count || code[at].Code != ILOpCode.Call || Target(code[at]).Key != ManyTreeMarker)
                return false;
            marker = ManyTreeMarker;
        }
        if (!standalone || md.GetGenericParameters().Count != 0 || DeclaredNonNull(spec, 1, node))
            throw new Unsupported("use a separate Boolean node spec with a nullable input");
        if ((pair || postorder) && (many || DeclaredNonNull(spec, 2, node) || m.HasAttribute(spec.H, "SeparateInputsAttribute") ||
            postorder && DeclaredNonNull(spec, 3, node)))
            throw new Unsupported("use nullable inputs without SeparateInputs");
        var capture = start == 0 ? null : ReadCapture(m, code, start, node);
        int pos = start;
        Instruction Take() => pos < code.Count ? code[pos++] : throw BadNodeSpec();
        Callee Target(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        void Marker(string key)
        {
            var x = Take();
            if (x.Code != ILOpCode.Call || Target(x) is not { HasThis: false, MethodArgs: [var type] } callee ||
                type != node || callee.Key != key) throw BadNodeSpec();
        }
        if (Take().Argument != 0 || moving && Take().Argument != 2 || Take().Code != Ldstr) throw BadNodeSpec();
        if (right != null && Take().Code != Ldstr) throw BadNodeSpec();
        string[] links = many
            ? [link, right!, .. NodeFieldNames(m, IntLiteral(Take()) ?? 0, Take(), Take)]
            : right != null ? [link, right] : [link];
        Marker(marker);
        if (links.Distinct().Count() != links.Length)
            throw new Unsupported("IsTree needs distinct child fields");
        if (many && keyed) throw new Unsupported("ordered tree keys require two links");
        void Assume()
        {
            var assume = Take();
            if (assume.Code != ILOpCode.Call || Target(assume).Key != "Prove::Assume(Boolean)Void") throw BadNodeSpec();
        }
        bool predicate = !tree && !pair && pos < code.Count && code[pos].Code != ILOpCode.Call;
        bool Negation()
        {
            if (pos >= code.Count || code[pos].Code != Ldc_i4_0) return false;
            pos++;
            if (Take().Code != Ceq) throw BadNodeSpec();
            return true;
        }
        bool negate = predicate && Negation();
        if (!predicate) Assume();
        bool separate = false;
        if (moving)
        {
            if (DeclaredNonNull(spec, 3, node) || m.HasAttribute(spec.H, "SeparateInputsAttribute"))
                throw new Unsupported("use two nullable forest inputs without SeparateInputs");
            if (pos + 2 < code.Count && code[pos + 2].Code == ILOpCode.Call &&
                Target(code[pos + 2]).Key == DisjointTreesMarker)
            {
                if (Take().Argument != 0 || Take().Argument != 2) throw BadNodeSpec();
                Marker(DisjointTreesMarker);
                Assume();
                separate = true;
            }
        }
        if (addedChild)
        {
            if (DeclaredNonNull(spec, 3, node) || Take().Argument != 2 || Take() is not { Code: Ldstr } other ||
                m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(other.Operand))) != link)
                throw new Unsupported("use the same child field on the separate nullable subtree");
            Marker(ChildCollectionMarker);
            Assume();
            if (Take().Argument != 0 || Take().Argument != 2)
                throw new Unsupported("inserting or replacing a subtree requires DisjointTrees");
            Marker(DisjointTreesMarker);
            Assume();
        }
        string? position = null;
        if (editing && pos + 2 < code.Count && code[pos].Argument == 0 && code[pos + 1].Argument == 1)
        {
            pos += 2;
            if (moving && (Take().Argument != 2 || Take().Argument != 3)) throw BadNodeSpec();
            if (pos >= code.Count || code[pos].Code != ILOpCode.Call ||
                (moving ? Target(code[pos]).Key != MoveSlotMarker : Target(code[pos]).Key is not (ChildSlotMarker or InsertSlotMarker)))
                throw BadNodeSpec();
            position = Target(code[pos]).Key;
            Marker(position);
            Assume();
        }
        NodeProjection? projection = null;
        string? sortKey = null;
        string ReadKey(string property = SortedMarker)
        {
            if (Take() is not { Code: Ldstr } key) throw BadNodeSpec();
            Marker(property);
            return m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(key.Operand)));
        }
        bool orderedKeys = false;
        var levels = tree && !many && !collection && capture == null && arity == 1
            ? ReadLevelSpec(spec, code, pos, node) : null;
        var levelQuery = levels?.Claim as LevelQuery;
        NodeFormula? sequences = null;
        if (pair && tree)
        {
            string Field() => Take() is { Code: Ldstr } name
                ? m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(name.Operand))) : throw BadNodeSpec();
            if (Take().Argument != 1 || Field() != link || Field() != right) throw BadNodeSpec();
            Marker(TreeMarker);
            Assume();
            sequences = ReadStackComparison(spec, code, pos, node, pair: true) ?? throw BadNodeSpec();
        }
        var branch = keyed && capture == null && arity == 2 && pos + 1 < code.Count &&
            code[pos].Argument == 0 && code[pos + 1].Code == ILOpCode.Call
            ? ReadBranchSpec(spec, code, pos, node) : null;
        if (branch != null) keyed = false;
        var search = postorder ? ReadPostorderSpec(spec, code, pos, node) : null;
        var aggregate = !postorder && branch == null && sequences == null && levels == null && right != null && !many && (!keyed || capture != null)
            ? TreeAggregateSpec(spec, code, pos, node, capture) : null;
        var query = aggregate?.Claim as TreeAggregate;
        if (tree && capture != null && query == null) throw BadNodeSpec();
        if (levelQuery != null) sortKey = levelQuery.Key;
        else if (query != null) sortKey = query.Key;
        else if (keyed)
        {
            if (pos + 2 >= code.Count || code[pos].Argument != 0 || code[pos + 1] is not { Code: Ldstr } fieldName ||
                code[pos + 2].Code != ILOpCode.Call) throw BadNodeSpec();
            if (Target(code[pos + 2]).Key == InOrderMarker)
            {
                pos++;
                sortKey = ReadKey(InOrderMarker);
                Assume();
                orderedKeys = true;
            }
            else
            {
                // Leave this snapshot on the spec path. ReadNodeFormula
                // verifies the marker, field, requested key and comparison.
                sortKey = m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(fieldName.Operand)));
            }
        }
        else if (pair && !tree)
        {
            if (Take().Argument != 1 || Take() is not { Code: Ldstr } second ||
                m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(second.Operand))) != link)
                throw new Unsupported("both acyclic inputs must use the same link");
            Marker(AcyclicMarker);
            Assume();
            if (pos + 1 < code.Count && code[pos].Argument == 0 && code[pos + 1].Argument == 1)
            {
                pos += 2;
                Marker(DisjointMarker);
                Assume();
                if (Take().Argument != 0) throw BadNodeSpec();
                sortKey = ReadKey();
                Assume();
                if (Take().Argument != 1 || ReadKey() != sortKey) throw BadNodeSpec();
                Assume();
            }
            else if (pos + 2 < code.Count && code[pos + 1].Code == Ldstr &&
                code[pos + 2].Code == ILOpCode.Call && Target(code[pos + 2]).Key == SortedMarker)
                throw new Unsupported("sorted input chains may share nodes. Use Disjoint before Sorted only if justified");
        }
        else if (tree && !pair && !collection && pos + 1 < code.Count && code[pos].Argument == 0 && code[pos + 1].Code == Ldstr)
        {
            if (many) throw new Unsupported("in-order traversal requires two links");
            pos++;
            sortKey = ReadKey(InOrderMarker);
            if (pos < code.Count && code[pos].Code == ILOpCode.Call &&
                Target(code[pos]).Key == "Prove::Assume(Boolean)Void")
            {
                Assume();
                keyed = orderedKeys = true;
            }
            else
            {
                predicate = true;
                negate = Negation();
            }
        }

        bool shared = pair && sortKey == null;
        var expectation = predicate ? new PredicateInput() : null;
        var domain = moving ? NodeDomain.Forest : keyed ? NodeDomain.TreeKeys : tree ? NodeDomain.Tree :
            shared ? NodeDomain.SharedChains : pair ? NodeDomain.DisjointChains : NodeDomain.Chain;
        var traversal = !postorder && branch == null && domain == NodeDomain.Tree && !pair && !many && !collection && !predicate
            ? TraversalSpec(m, code, pos, node) : null;
        var comparison = search ?? branch ?? (domain == NodeDomain.Tree && arity == 1 && !many && !collection && !predicate
            ? levels ?? ReadTreeComparison(spec, code, pos, node) ?? ReadStackComparison(spec, code, pos, node) : null);
        var formula = sequences ?? comparison ?? aggregate ?? traversal ?? ReadNodeFormula(spec, code, pos, node, arity, domain, sortKey, expectation, capture);
        if (query == null && keyed && !orderedKeys && formula.Keys != KeyOperation.Contains)
            throw new Unsupported("tree updates require strictly increasing input keys");
        if (formula.Keys == KeyOperation.Contains)
        {
            predicate = true;
            expectation = new PredicateInput();
        }
        string resultType = postorder ? node : formula.Claim is TreeSequences ? (pair ? "Boolean" : "Int32[]") :
            levelQuery?.ResultType ?? (comparison != null ? "Int32" : query?.ResultType ?? (predicate ? "Boolean" : node));
        var ctor = formula.Constructor;
        if (ctor != null) RequireEmptyConstructor(ctor);
        if (formula.Target is not { Def: { } method, TypeArgs: [], MethodArgs: [] } target ||
            target.Sig.ParameterTypes.Length != arity || target.Sig.ParameterTypes[0] != node ||
            secondType != null && target.Sig.ParameterTypes[1] != secondType ||
            (postorder || addedChild || moving) && target.Sig.ParameterTypes[2] != node ||
            moving && (target.Sig.ParameterTypes[3] != "Int32" || target.Sig.ReturnType != "Void") ||
            target.HasThis != (ctor != null) ||
            target.Sig.ReturnType != resultType &&
                !((editing || traversal != null) && target.Sig.ReturnType == "Void") ||
            ctor != null && DeclaringType(ctor) != DeclaringType(method))
            throw BadNodeSpec();
        var owner = method.M.R.GetMethodDefinition(method.H).GetDeclaringType();
        var receiver = method.M.R.GetTypeDefinition(owner);
        if (receiver.GetGenericParameters().Count != 0 ||
            receiver.GetMethods().Any(h => method.M.R.GetString(method.M.R.GetMethodDefinition(h).Name) == ".cctor") ||
            ctor != null && (method.M != ctor.M || receiver.BaseType.IsNil ||
                method.M.TypeName(receiver.BaseType) != "System.Object" || receiver.GetFields().Count != 0))
            throw new Unsupported("a stateful receiver or type initializer in a node transformation");

        bool inPlace = target.Sig.ReturnType == "Void";
        bool orderedChain = !tree && !pair && !predicate && formula.OrderedBy != null;
        var edit = ChildEdit.None;
        int[]? order = null;
        bool reverse = false;
        StableGroups? groups = null;
        ChainOrder? sequence = null;
        ChainLookup? lookup = null;
        var claim = formula.Claim;

        // Match the actual returned value. An earlier comparison stored in
        // a dead local must never replace the property returned by the spec.
        if (query != null)
        {
            if (m.HasAttribute(spec.H, "NoOverflowAttribute"))
                throw new Unsupported("overflow checking in a recursive tree aggregate");
        }
        else if (start == 5)
        {
            if (formula.OrderedBy != null ||
                claim is not NodeCheck(SameNodesMarker, [NodeResult, FrozenNodes { Source: StableGroups grouping }]))
                throw BadNodeSpec();
            groups = grouping;
            sortKey = groups.Field;
        }
        else if (formula.OrderedBy != null)
        {
            if (orderedChain) sortKey = formula.OrderedBy;
            if (formula.OrderedBy != sortKey || predicate) throw BadNodeSpec();
            bool correctSet = claim switch
            {
                NodeCheck(TreeKeysMarker, _) => keyed,
                NodeCheck(SameNodeSetMarker, [NodeResult, CombinedChains]) => pair && !shared,
                NodeCheck(SameNodeSetMarker, [NodeResult, ChainImage(0, 0, _)]) => orderedChain,
                _ => false
            };
            if (!correctSet) throw BadNodeSpec();
        }
        else if (claim is KeyLookup)
        {
            if (!orderedKeys || !keyed || formula.Keys != KeyOperation.Lookup || method.M != m) throw BadNodeSpec();
        }
        else if (claim is TreeSequences values) sortKey = values.Key;
        else if (keyed && !predicate || pair && !shared) throw BadNodeSpec();
        else if (predicate || shared)
        {
            NodeValue Operand(NodeValue value)
            {
                while (predicate && value is NodeNegation(var inner))
                {
                    negate = !negate;
                    value = inner;
                }
                return value;
            }
            if (Operand(claim) is not NodeEquality(var lhs, var rhs)) throw BadNodeSpec();
            var a = Operand(lhs);
            var b = Operand(rhs);
            var expected = a is NodeResult ? b : b is NodeResult ? a : throw BadNodeSpec();
            if (shared) projection = expected as NodeProjection ?? throw BadProjection();
            else if (expected != expectation) throw BadNodeSpec();
        }
        else if (moving)
        {
            if (claim is not NodeCheck(ChildMovedMarker,
                [NodeInput(0), NodeInput(1), NodeInput(2), NodeInput(3), TreeSnapshot])) throw BadNodeSpec();
            edit = ChildEdit.Move;
        }
        else if (editing)
        {
            if (claim is not NodeCheck(var post, [var root, TreeSnapshot, NodeInput(1), ..] args) ||
                (inPlace ? root is not NodeInput(0) : root is not NodeResult) ||
                (addedChild ? args is not [_, _, _, NodeInput(2)] : args.Length != 3)) throw BadNodeSpec();
            edit = post switch
            {
                ChildInsertedMarker when addedChild => ChildEdit.Insert,
                ChildReplacedMarker when addedChild => ChildEdit.Replace,
                ChildRemovedMarker when !addedChild => ChildEdit.Remove,
                RecursiveRemovalMarker when !addedChild => ChildEdit.RemoveEverywhere,
                _ => throw BadNodeSpec()
            };
            if (position != null && (edit == ChildEdit.RemoveEverywhere ||
                (position == InsertSlotMarker) != (edit == ChildEdit.Insert)))
                throw new Unsupported("the child position assumption must match the root edit");
        }
        else if (tree && traversal == null && comparison == null)
        {
            if (claim is NodeCheck(PermutationMarker, [NodeResult, TreeSnapshot, NodeNames(var sources)]))
            {
                if (collection) throw new Unsupported("use ChildOrder for child collections");
                order = sources.Select(name => Array.IndexOf(links, name)).ToArray();
                if (order.Length != links.Length || order.Contains(-1) || order.Distinct().Count() != links.Length)
                    throw new Unsupported("expected each original child field exactly once");
            }
            else
            {
                reverse = claim switch
                {
                    NodeCheck(OrderMarker, [NodeResult, TreeSnapshot, NodeNumber(0)]) => false,
                    NodeCheck(OrderMarker, [NodeResult, TreeSnapshot, NodeNumber(1)]) => true,
                    NodeCheck(OrderMarker, _) => throw new Unsupported("expected ChildOrder.Original or ChildOrder.Reverse"),
                    NodeCheck(SameTreeMarker, [NodeResult, TreeSnapshot]) => false,
                    NodeCheck(MirrorMarker, [NodeResult, TreeSnapshot]) => true,
                    _ => throw BadNodeSpec()
                };
                order = Enumerable.Range(0, links.Length).ToArray();
                if (reverse) Array.Reverse(order);
            }
        }
        else if (claim is NodeCheck(SameNodesMarker, [NodeResult, ChainOrder expected]))
            sequence = expected;
        else if (claim is NodeEquality(NodeResult, ChainLookup rhsIndex)) lookup = rhsIndex;
        else if (claim is NodeEquality(ChainLookup lhsIndex, NodeResult)) lookup = lhsIndex;
        else if (traversal == null && comparison == null) throw BadNodeSpec();

        if (world.Types.GetValueOrDefault(node) is not var (nm, nh) || nm != method.M)
            throw new Unsupported("node and transformation must be in the same assembly");
        var td = nm.R.GetTypeDefinition(nh);
        if (td.BaseType.IsNil || nm.TypeName(td.BaseType) != "System.Object" ||
            (td.Attributes & (TypeAttributes.ExplicitLayout | TypeAttributes.Abstract)) != 0 ||
            td.GetGenericParameters().Count != 0 || InvariantOf(node) != null ||
            td.GetMethods().Any(h => nm.R.GetString(nm.R.GetMethodDefinition(h).Name) is ".cctor" or "Finalize"))
            throw new Unsupported("unsupported node class layout or invariants");
        int FieldToken(string name)
        {
            var links = td.GetFields().Where(h => nm.R.GetString(nm.R.GetFieldDefinition(h).Name) == name).ToArray();
            if (links is not [var field] || nm.FieldNullness(field) == 1 ||
                nm.R.GetFieldDefinition(field).Attributes.HasFlag(FieldAttributes.Static) ||
                nm.R.GetFieldDefinition(field).DecodeSignature(new TypeText(nm), null) != node)
                throw new Unsupported("expected a nullable instance link to the same node type");
            return MetadataTokens.GetToken(field);
        }
        if (collection)
        {
            var fields = td.GetFields().Where(h => nm.R.GetString(nm.R.GetFieldDefinition(h).Name) == link).ToArray();
            if (fields is not [var field] || nm.R.GetFieldDefinition(field).Attributes.HasFlag(FieldAttributes.Static))
                throw new Unsupported("expected an instance field for the child collection");
            string type = nm.R.GetFieldDefinition(field).DecodeSignature(new TypeText(nm), null);
            bool list = type == $"System.Collections.Generic.List`1<{node}>";
            if (!list && type != node + "[]")
                throw new Unsupported("expected a node array or List of nodes");
            var children = new LinkProgram(this, method, NodeBody(method, list && !moving), MetadataTokens.GetToken(field), target.HasThis);
            if (!list && edit is not (ChildEdit.None or ChildEdit.Replace))
                throw new Unsupported("changing the child count requires List<T>");
            bool overflow = m.HasAttribute(spec.H, "NoOverflowAttribute");
            if (moving) children.VerifyMove(node, overflow, separate, position != null);
            else children.VerifyChildren(node, list, reverse, overflow, edit, position != null, inPlace,
                td.Attributes.HasFlag(TypeAttributes.Sealed));
            return true;
        }
        int first = FieldToken(link);
        var program = new LinkProgram(this, method, NodeBody(method), first, target.HasThis);
        if (sortKey != null)
        {
            var keys = td.GetFields().Where(h => nm.R.GetString(nm.R.GetFieldDefinition(h).Name) == sortKey).ToArray();
            if (keys is not [var key] || nm.R.GetFieldDefinition(key).Attributes.HasFlag(FieldAttributes.Static) ||
                nm.R.GetFieldDefinition(key).DecodeSignature(new TypeText(nm), null) != "Int32")
                throw new Unsupported("ordering requires an Int32 instance field");
            if (claim is KeyLookup found && found.Field != MetadataTokens.GetToken(key)) throw BadNodeSpec();
            if (claim is TreeSequences sequencesClaim)
                program.VerifyTreeSequences(sequencesClaim, FieldToken(right!), MetadataTokens.GetToken(key), node, pair);
            else if (levelQuery != null) program.VerifyLevels(levelQuery, FieldToken(right!), MetadataTokens.GetToken(key), node);
            else if (query != null) program.VerifyAggregate(query, FieldToken(right!), MetadataTokens.GetToken(key));
            else if (groups != null) program.VerifyStableGroups(node, MetadataTokens.GetToken(key), groups);
            else if (formula.Keys == KeyOperation.Preserve) program.VerifyKeyPreservation(FieldToken(right!));
            else if (keyed) program.VerifyTreeSet(node, FieldToken(right!), MetadataTokens.GetToken(key), formula.Keys, negate, orderedKeys);
            else if (right != null) program.VerifyInOrder(node, FieldToken(right), MetadataTokens.GetToken(key), negate);
            else if (orderedChain) program.VerifySortedChain(node, MetadataTokens.GetToken(key));
            else program.VerifySegments(node, MetadataTokens.GetToken(key));
        }
        else if (claim is PostorderSearch selection)
        {
            if (td.GetInterfaceImplementations().Count != 0 || td.GetMethodImplementations().Count != 0 ||
                td.GetMethods().Any(h => nm.R.GetString(nm.R.GetMethodDefinition(h).Name) is "Equals" or "GetHashCode"))
                throw new Unsupported("postorder keys require reference equality");
            program.VerifyPostorder(selection, FieldToken(right!), node);
        }
        else if (claim is BranchComparison fold)
            program.VerifyBranchComparison(fold, FieldToken(right!), node);
        else if (claim is StackComparison stack)
            program.VerifyStackComparison(stack, FieldToken(right!), node);
        else if (claim is TreeComparison reference)
            program.VerifyTreeComparison(reference, FieldToken(right!), node);
        else if (query?.Iterator is { } iterator)
        {
            int second = FieldToken(right!);
            ReadPreorder(iterator, node, first, second);
            program.VerifyAggregate(query, second, null);
        }
        else if (claim is Traversal walk)
        {
            int second = FieldToken(right!);
            if (walk.Cleared != first || walk.Successor != second)
                throw new Unsupported("expected a recursive iterator yielding the root, then both children in order");
            ReadPreorder(walk.Iterator, node, first, second);
            program.VerifyTraversal(second);
        }
        else if (predicate) program.VerifyWalk(negate);
        else if (projection != null) program.VerifyShared(projection);
        else if (sequence != null) program.VerifyOrder(sequence);
        else if (lookup != null) program.VerifyLookup(lookup);
        else program.VerifyTree(links.Select(FieldToken).ToArray(), order!);
        return true;
    }

    void RequireEmptyConstructor(MethodRef ctor)
    {
        if (NodeBody(ctor) is not [{ Argument: 0 }, { Code: ILOpCode.Call } init, { Code: Ret }])
            throw new Unsupported($"expected an empty constructor on {DeclaringType(ctor)} in a node proof");
        var parent = world.Resolve(ctor.M, MetadataTokens.EntityHandle(init.Operand));
        if (parent.Key != "System.Object::.ctor()Void") throw BadNodeSpec();
        RequireFrameworkMember(parent);
    }

    List<Instruction> NodeBody(MethodRef method, bool validateEnumerator = false)
    {
        var m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        if (md.RelativeVirtualAddress == 0 || (md.Attributes & MethodAttributes.Virtual) != 0)
            throw new Unsupported("expected a concrete nonvirtual node method");
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        var frame = new Frame { Method = method, Il = body.GetILReader() };
        if (!validateEnumerator && body.ExceptionRegions.Length != 0 || Instructions(frame, false) is not { Count: > 0 } code)
            throw new Unsupported("control flow in a node method");
        if (m.IsFSharp) NormalizeNodeInstructions(m, code);
        return code;
    }

    // Only fold straight-line sequences with no alternate entry point.
    // ReferenceEquals(x, null) tests the same link as a direct null branch.
    void NormalizeNodeInstructions(Module m, List<Instruction> code)
    {
        var targets = code.Where(x => x.Code.IsBranch()).Select(x => x.Target).ToHashSet();
        code.RemoveAll(x => !targets.Contains(x.Pc) && x.Code is Nop or Tail);
        bool Interior(int start, int end) => code.Skip(start + 1).Take(end - start).Any(x => targets.Contains(x.Pc));
        if (code is [{ Argument: 0 }, { Code: ILOpCode.Callvirt } init, { Argument: 0 }, { Code: ILOpCode.Pop }, ..]
            && !Interior(0, 3) && world.Resolve(m, MetadataTokens.EntityHandle(init.Operand)).Key == "System.Object::.ctor()Void")
        {
            code[1] = init with { Code = ILOpCode.Call };
            code.RemoveRange(2, 2);
        }
        for (int i = 0; i + 2 < code.Count; i++)
        {
            if (code[i].Code != Ldnull || code[i + 1].Code != ILOpCode.Call) continue;
            var target = world.Resolve(m, MetadataTokens.EntityHandle(code[i + 1].Operand));
            if (target.Key != "System.Object::ReferenceEquals(Object,Object)Boolean") continue;
            RequireFrameworkMember(target);
            int j = i + 2;
            bool negate = j + 2 < code.Count && code[j].Code == Ldc_i4_0 && code[j + 1].Code == Ceq;
            if (negate) j += 2;
            if (Interior(i, j)) continue;
            var branch = code[j];
            if (branch.Code is Brtrue or Brtrue_s or Brfalse or Brfalse_s)
            {
                bool onNull = (branch.Code is Brtrue or Brtrue_s) != negate;
                code[i] = branch with { Pc = code[i].Pc, Code = onNull ? Brfalse : Brtrue };
                code.RemoveRange(i + 1, j - i);
            }
            else if (negate && branch.Code == Ret)
            {
                code[i + 1] = code[i + 1] with { Code = Cgt_un };
                code.RemoveRange(i + 2, 2);
            }
        }
    }
}
