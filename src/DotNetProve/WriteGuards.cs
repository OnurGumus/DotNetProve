using System.Collections.Immutable;
using System.Reflection.Metadata;
using Conditions = System.Collections.Immutable.ImmutableHashSet<Proof.WriteTest>;

sealed partial class Proof
{
    // Predicates are relative to a method's entry. Never cache a caller's
    // SMT values, memory versions or alias choices in a method summary.
    internal sealed record TrackedField(string Owner, int Offset, Slot Slot);
    // A path contains only reference fields. The terminal scalar is kept
    // separately. Structural equality merges identical paths at joins.
    internal sealed record FieldPath(TrackedField Link, FieldPath? Next = null)
    {
        public FieldPath Append(FieldPath tail, int depth = 0)
        {
            if (depth >= MaxDepth) throw new Unsupported("a nested field path too deep");
            return new(Link, Next?.Append(tail, depth + 1) ?? tail);
        }
    }

    // A list position is relative to the callee's arguments. Never cache
    // the caller's symbolic index or the object selected at one call.
    internal readonly record struct ListPosition(int Argument, int Literal);
    internal readonly record struct Receiver(int Argument, FieldPath? Path = null,
        Allocation? Created = null, ListPosition? Position = null)
    {
        public Receiver Through(FieldPath suffix) => this with { Path = Path?.Append(suffix) ?? suffix };
    }

    internal sealed record GuardValue(Receiver Source, TrackedField? Field = null, int Literal = 0, bool Boolean = false, bool Identity = false)
    {
        public static GuardValue Constant(int n) => new(new Receiver(-2), Literal: n, Boolean: n is 0 or 1);
    }
    internal sealed record WriteTest(GuardValue Left, string Op, GuardValue Right, bool Negated);

    // A write requires every test on its path. When paths join, only
    // tests required on BOTH paths can remain necessary. Keep separate
    // conditions for each possible target of 'let x = if p then a else b'.
    internal readonly record struct WriteSource(ImmutableDictionary<Receiver, Conditions>? Targets,
        GuardValue? Scalar = null, WriteTest? Test = null)
    {
        // The compiler may compare and branch in one instruction, or
        // save the comparison as a Boolean and test it against zero.
        public WriteTest? Compare(string op, WriteSource right, bool negate = false)
        {
            if (Scalar is { } a && right.Scalar is { } b) return new(a, op, b, negate);
            if (op == "=" && Test is { } test &&
                right.Scalar is { Source.Argument: -2, Literal: 0 or 1 } literal)
                return test with { Negated = test.Negated ^ (literal.Literal == 0) ^ negate };
            return null;
        }

        public static WriteSource Argument(int index, string? type) =>
            new(ImmutableDictionary<Receiver, Conditions>.Empty.Add(new(index), Conditions.Empty),
                type is "Boolean" or "Int32" or "UInt32" ? new(new Receiver(index), Boolean: type == "Boolean") : null);

        public static WriteSource Fresh(Allocation allocation) =>
            new(ImmutableDictionary<Receiver, Conditions>.Empty.Add(new(-1, Created: allocation), Conditions.Empty));

        public WriteSource At(GuardValue? index)
        {
            // A value read from a mutable field need not be the same by
            // the next iteration. Track only integer arguments and literals.
            if (index is not { Field: null } || Targets == null ||
                Targets.Keys.Any(t => t.Created != null || t.Path != null || t.Position != null)) return default;
            var position = new ListPosition(index.Source.Argument, index.Literal);
            return new(Targets.ToImmutableDictionary(p => p.Key with { Position = position }, p => p.Value));
        }

        public WriteSource Follow(FieldPath? path, ReferenceLinks links)
        {
            // A fresh wrapper can lead straight back to an argument.
            // Merge shared children at each step before following the next.
            var current = this;
            for (var step = path; step != null; step = step.Next)
            {
                if (current.Targets == null) return default;
                WriteSource? result = null;
                foreach (var (target, tests) in current.Targets)
                {
                    var child = links.Read(target, step.Link);
                    result = child.JoinReturn(result, tests);
                }
                current = result ?? default;
            }
            return current;
        }

        // null means no return seen yet. An unknown return (default
        // WriteSource) must invalidate the whole set of alternatives.
        public WriteSource JoinReturn(WriteSource? prior, Conditions path) =>
            prior is { } previous ? previous.Merge(Conditions.Empty, this, path)
                : new(Targets?.ToImmutableDictionary(p => p.Key, p => p.Value.Union(path)));

        public WriteSource Merge(Conditions path, WriteSource other, Conditions otherPath)
        {
            var scalar = Scalar == other.Scalar ? Scalar : null;
            if (Targets == null || other.Targets == null)
                return new(null, scalar, Test == other.Test ? Test : null);
            if (ReferenceEquals(Targets, other.Targets)) return this with { Scalar = scalar };
            var merged = ImmutableDictionary.CreateBuilder<Receiver, Conditions>();
            foreach (var (arg, tests) in Targets) merged[arg] = tests.Union(path);
            foreach (var (arg, tests) in other.Targets)
            {
                var incoming = tests.Union(otherPath);
                merged[arg] = merged.TryGetValue(arg, out var prior) ? prior.Intersect(incoming) : incoming;
            }
            return new(merged.ToImmutable(), scalar);
        }
    }

    // A helper may store into its argument. Its caller can resolve that
    // argument to a fresh local, or forward the store to its own caller.
    sealed record LinkStore(WriteSource Target, TrackedField Field, WriteSource Value);

    sealed class WriteSummary
    {
        public readonly Dictionary<FieldWrite, Conditions> Writes = new();
        public TrackedField? Getter;
        public WriteSource? Returned;
        public readonly HashSet<int> TrackedStores = new();
        public bool HasPublication;
        public ReferenceLinks ExitLinks { get; private set; } = ReferenceLinks.Empty;
        Conditions? _exitPath;

        public void Return(WriteSource? value, Conditions path, ReferenceLinks links)
        {
            if (value is { } result) Returned = result.JoinReturn(Returned, path);
            ExitLinks = _exitPath == null ? links : ExitLinks.Merge(_exitPath, links, path);
            _exitPath = _exitPath?.Intersect(path) ?? path;
        }

        // A small chain of factories can double the graph at every call.
        // Bound expansion of nested summaries and fall back to normal havoc.
        const int MaxCopiedAllocations = 1024;
        int _copiedAllocations;

        // Even different formal parameters may alias. After a possible
        // store to this field its entry value no longer describes a load.
        bool Written(TrackedField? field) => field != null &&
            Writes.Keys.Any(w => w.Owner == field.Owner && w.Offset == field.Offset);

        public void KeepStableGuards()
        {
            foreach (var (write, tests) in Writes.ToArray())
                Writes[write] = tests.Except(tests.Where(t => Written(t.Left.Field) || Written(t.Right.Field)));
        }

        public WriteSource Load(WriteSource receiver, TrackedField field, ReferenceLinks links) =>
            field.Slot.Kind == 'o' ? receiver.Follow(new(field), links) : new(null, Read(receiver, field));

        GuardValue? Read(WriteSource receiver, TrackedField field)
        {
            if (receiver.Targets is not { Count: 1 } targets || Written(field)) return null;
            var target = targets.Keys.Single();
            return target.Created == null ? new(target, field, Boolean: field.Slot.Type == "Boolean") : null;
        }

        public bool Add(WriteSource source, FieldWrite write, Conditions path)
        {
            if (source.Targets == null) return false;
            foreach (var (arg, tests) in source.Targets)
            {
                if (arg.Created != null) continue;
                var key = write with { Target = arg };
                var necessary = tests.Union(path);
                Writes[key] = Writes.TryGetValue(key, out var prior) ? prior.Intersect(necessary) : necessary;
            }
            return true;
        }

        // Substitute actual arguments into a direct helper's summary.
        // A missing value weakens the guard, never removes the write.
        public bool Include(WriteSummary helper, List<WriteSource> values, int start, Conditions path,
            ReferenceLinks links, out WriteSource result, out List<LinkStore>? stores)
        {
            result = default;
            stores = null;
            WriteSource Actual(Receiver target)
            {
                if (target.Argument >= values.Count - start) return default;
                var source = values[start + target.Argument];
                if (target.Position is { } index)
                {
                    if (index.Argument >= values.Count - start) return default;
                    source = source.At(index.Argument < 0 ? GuardValue.Constant(index.Literal)
                        : values[start + index.Argument].Scalar);
                }
                return source.Follow(target.Path, links);
            }
            WriteSource Map(GuardValue value)
            {
                if (value.Source.Argument < 0) return new(null, value);
                var source = Actual(value.Source);
                if (value.Field != null) return new(null, Read(source, value.Field));
                if (value.Boolean && source.Scalar?.Boolean != true && source.Test == null) return default;
                return source;
            }
            WriteTest? MapTest(WriteTest test)
            {
                if (!test.Left.Identity)
                    return Map(test.Left).Compare(test.Op, Map(test.Right), test.Negated);

                if (Actual(test.Left.Source).Targets is not { Count: 1 } left ||
                    Actual(test.Right.Source).Targets is not { Count: 1 } right) return null;
                var a = left.Keys.Single();
                var b = right.Keys.Single();
                // A local allocation cannot alias any entry object. Resolve
                // it here, before the caller's allocation IDs go out of scope.
                if (a.Created != null || b.Created != null)
                    return new(GuardValue.Constant(a.Created == b.Created ? 1 : 0), "=",
                        GuardValue.Constant(1), test.Negated);
                if (a.Path != null || a.Position != null || b.Path != null || b.Position != null) return null;
                return test with { Left = new(a, Identity: true), Right = new(b, Identity: true) };
            }
            Conditions MapTests(Conditions tests)
            {
                var required = Conditions.Empty;
                foreach (var test in tests)
                    if (MapTest(test) is { } mapped) required = required.Add(mapped);
                return required;
            }

            // Return guards describe the callee's entry, before its writes.
            // One substitution per call site. Reusing the same child twice
            // preserves identity, but calling the factory twice never does.
            var copies = new Dictionary<Allocation, Allocation>();
            WriteSource Substitute(WriteSource value, int depth)
            {
                if (value.Targets == null) return default;
                if (depth > MaxDepth) throw new Unsupported("a nested allocation too deep");
                WriteSource? returned = null;
                foreach (var (target, tests) in value.Targets)
                {
                    WriteSource source;
                    if (target.Created is { } original)
                    {
                        if (!copies.TryGetValue(original, out var copy))
                        {
                            if (++_copiedAllocations > MaxCopiedAllocations)
                                throw new Unsupported("too many nested allocations in a field summary");
                            var children = original.Links.Keys.ToImmutableDictionary(field => field,
                                field => Substitute(helper.ExitLinks.Read(target, field), depth + 1));
                            copy = new(original.Type, children);
                            copies.Add(original, copy);
                        }
                        source = WriteSource.Fresh(copy);
                    }
                    else source = Actual(target);
                    returned = source.JoinReturn(returned, MapTests(tests));
                }
                return returned ?? default;
            }
            if (helper.Returned is { } returned) result = Substitute(returned, 0);
            // Substitute all final links against the same pre-call graph
            // before applying any of them. In particular, a swap needs
            // both original children and one allocation map for the call.
            if (helper.HasPublication)
            {
                stores = new();
                foreach (var ((owner, field), child) in helper.ExitLinks.Publications)
                    stores.Add(new(Actual(owner), field, Substitute(child, 0)));
            }
            foreach (var (write, tests) in helper.Writes)
            {
                var required = path.Union(MapTests(tests));
                if (!Add(Actual(write.Target), write, required)) return false;
            }
            return true;
        }
    }

    TrackedField? ReadTrackedField(Module m, int token)
    {
        var (layout, offset, slot) = Field(m, token);
        if (layout.IsValueType) return null;
        if (slot.Kind == 'o' && IsSealed(slot.RequireType())) return new(layout.Type, offset, slot);
        return slot is { Kind: 's', StackWidth: 32, Number: NumberKind.Bits }
            && !IsStruct(slot) && (slot.Bits == 32 || slot.Type == "Boolean")
            ? new(layout.Type, offset, slot) : null;
    }

    static WriteTest? BranchGuard(ILOpCode code, List<WriteSource> values)
    {
        if (code is not (>= ILOpCode.Brfalse_s and <= ILOpCode.Blt_un_s or >= ILOpCode.Brfalse and <= ILOpCode.Blt_un))
            return null;
        string op = BlockRules.BranchTest((int)code);
        bool negate = InstructionSemantics.NegatesTest((int)code);
        if (op.Length == 0) return values[^1].Compare("=", new(null, GuardValue.Constant(0)), !negate);
        return values[^2].Compare(op, values[^1], negate);
    }

    Cond WriteCondition(Conditions tests, Val[] args, ImmutableDictionary<int, string> mem,
        Func<Receiver, Dictionary<int, Cond>?> resolve)
    {
        // A nested guard is useful only where its receiver is known.
        // An unresolved or null receiver must never disable a write.
        Val? Entry(GuardValue input, out Cond known)
        {
            known = Cond.True;
            int index = input.Source.Argument;
            if (index < 0) return Smt.Const(unchecked((uint)input.Literal), 32);
            if (index >= args.Length || args[index] is not { } v) return null;
            if (input.Identity) return ObjectId(v);
            if (input.Field is not { } field)
                return v is { Width: 32, Number: NumberKind.Bits } ? v : null;
            if (resolve(input.Source) is not { } targets) return null;
            known = Cond.False;
            Val value = Smt.Const(0, 32);
            foreach (var (region, selected) in targets)
            {
                if (_regions[region].Fields?.Type != field.Owner) return null;
                var at = new RefV(region, Smt.Const((ulong)field.Offset, 64));
                value = _s.Ite(selected, LoadScalar(mem, at, field.Slot), value);
                known = _s.Or(known, selected);
            }
            return value;
        }
        Cond condition = Cond.True;
        foreach (var test in tests)
            if (Entry(test.Left, out var a) is { } left && Entry(test.Right, out var b) is { } right)
            {
                var holds = _s.Compare(test.Op, left, right);
                var unknown = _s.Not(_s.And(a, b));
                condition = _s.And(condition, _s.Or(unknown, test.Negated ? _s.Not(holds) : holds));
            }
        return condition;
    }
}
