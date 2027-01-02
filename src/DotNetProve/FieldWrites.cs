using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using Conditions = System.Collections.Immutable.ImmutableHashSet<Proof.WriteTest>;

sealed partial class Proof
{
    // Summaries name formal arguments (including this) and field intervals.
    // Map them to the caller's regions afresh at each call. Two arguments
    // can be the same object, so union their writes before restricting memory.
    readonly record struct FieldWrite(Receiver Target, string Owner, int Offset, int Bytes);
    readonly Dictionary<MethodRef, WriteSummary?> _fieldWrites = new();

    ImmutableDictionary<int, string>? FieldFrame(ImmutableDictionary<int, string> mem,
        Val[] args, MethodRef method, HashSet<int> reached)
    {
        try
        {
            var summary = FieldWrites(method, 0);
            return summary == null ? null : ApplyFieldWrites(mem, args, summary, reached);
        }
        catch (Unsupported) { return null; }
    }

    ImmutableDictionary<int, string>? LoopFieldFrame(Frame f, Loop loop, State entry)
    {
        if (loop.Children.Count != 0 || loop.Frames.Count != 0 || AddressTaken(f.Il).Any(a => !HeldArray(f, a.IsArg, a.Index)))
            return null;
        try
        {
            var summary = AnalyzeFieldWrites(f.Method, 0, loop);
            if (summary == null) return null;
            if (summary.Writes.Count == 0) return entry.Mem;
            // A field read before a store in this iteration can still see
            // the previous iteration's store, even through another alias.
            summary.KeepStableGuards();
            return ApplyFieldWrites(entry.Mem, [.. entry.Args, .. entry.Locals], summary, null);
        }
        catch (Unsupported) { return null; }
    }

    Val? ReceiverRoot(Receiver receiver, Val[] args)
    {
        if (receiver.Argument < 0 || receiver.Argument >= args.Length ||
            args[receiver.Argument] is not { } root) return null;
        if (receiver.Position is not { } index) return root;
        if (root.List is not { Keep: null } list || index.Argument >= args.Length) return null;
        Val position = index.Argument < 0 ? Smt.Const(unchecked((uint)index.Literal), 32) : args[index.Argument];
        return position is { Width: 32, Number: NumberKind.Bits } ? list.At(position) : null;
    }

    Func<Receiver, Dictionary<int, Cond>?> EntryReceivers(Val[] args, ImmutableDictionary<int, string> mem)
    {
        // Resolve paths from entry memory only. For a choice of parents,
        // each child can be reached through several links. Union the paths
        // selecting that physical object, including aliases of direct inputs.
        var resolved = new Dictionary<Receiver, Dictionary<int, Cond>>();
        Dictionary<int, Cond>? Resolve(Receiver receiver)
        {
            if (resolved.TryGetValue(receiver, out var known)) return known;
            if (ReceiverRoot(receiver, args) is not { } root) return null;
            var targets = new Dictionary<int, Cond>();
            bool Include(Val obj, Cond path)
            {
                if (obj.Obj?.Beyond != null || ObjectId(obj) is not { } id) return false;
                foreach (int k in ObjectRegions(obj))
                {
                    if (!_regions[k].IsObject) return false;
                    var selected = _s.And(path, _s.Compare("=", id, IdOf(k)));
                    if (selected.K == false) continue;
                    targets[k] = targets.TryGetValue(k, out var prior) ? _s.Or(prior, selected) : selected;
                }
                return true;
            }

            if (!Include(root, Cond.True)) return null;
            for (var step = receiver.Path; step != null; step = step.Next)
            {
                var parents = targets;
                targets = new();
                var link = step.Link;
                foreach (var (parent, selected) in parents)
                {
                    if (_regions[parent].Fields?.Type != link.Owner) return null;
                    var at = new RefV(parent, Smt.Const((ulong)link.Offset, 64));
                    var child = LoadObjectReference(mem, at, link.Slot.RequireType());
                    if (!Include(child, selected)) return null;
                }
            }
            return resolved[receiver] = targets;
        }

        return Resolve;
    }

    ImmutableDictionary<int, string>? ApplyFieldWrites(ImmutableDictionary<int, string> mem,
        Val[] args, WriteSummary summary, HashSet<int>? reached)
    {
        var resolve = EntryReceivers(args, mem);
        var frame = new WriteFrame(mem);
        var regions = new HashSet<int>();
        foreach (var (write, tests) in summary.Writes)
        {
            var guard = WriteCondition(tests, args, mem, resolve);
            if (guard.K == false) continue;
            if (resolve(write.Target) is not { } targets) return null;
            if (reached != null && ObjectRegions(args[write.Target.Argument]).Any(k => !reached.Contains(k)))
                return null;
            foreach (var (k, selected) in targets)
            {
                if (_regions[k].Fields?.Type != write.Owner || _constantMem.ContainsKey(k)) return null;
                var start = Smt.Const((ulong)write.Offset, 64);
                var end = Smt.Const((ulong)(write.Offset + write.Bytes), 64);
                var enabled = _s.And(guard, selected);
                frame.Segments.Add(frame.Segments.Count, new(k, start, _s.Ite(enabled, end, start)));
                regions.Add(k);
            }
        }
        var changed = mem;
        foreach (int k in regions)
            changed = changed.SetItem(k, UnknownObject(k));
        var kept = RestrictWrites(frame, mem, changed);
        KeepSequences(mem, kept, summary);
        return kept;
    }

    // Recursion, unsupported IL or an unknown write receiver leave the
    // ordinary call model intact. A provisional null prevents a recursive
    // call from seeing an incomplete summary.
    WriteSummary? FieldWrites(MethodRef method, int depth) =>
        ReferenceEffects(method, depth) is { HasPublication: false } summary ? summary : null;

    // Ordinary scalar frames must never consume a summary that changes
    // caller-visible links. Only use one where the store is also applied.
    WriteSummary? ReferenceEffects(MethodRef method, int depth)
    {
        if (_fieldWrites.TryGetValue(method, out var known)) return known;
        if (depth > MaxDepth || IsCtor(method) || ReferenceAssembly(method.M)) return null;
        // Exit links describe a normal return. An exception may escape
        // before any of those stores, or after just a prefix of them.
        if (method.M.HasAttribute(method.H, "ThrowsAttribute") ||
            method.M.HasAttribute(method.H, "MustThrowAttribute")) return null;
        _fieldWrites[method] = null;
        var summary = AnalyzeFieldWrites(method, depth);
        if (summary?.HasPublication == true && !ScanArgumentAccess(method, depth, summary)) return null;
        return _fieldWrites[method] = summary;
    }

    // A validated loop body is a forward-only fragment. Its test and
    // annotations are read-only. Analyze one iteration up to each exit.
    WriteSummary? AnalyzeFieldWrites(MethodRef method, int depth, Loop? loop = null)
    {
        var m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        var sig = md.DecodeSignature(new TypeText(m), null);
        int argc = sig.ParameterTypes.Length + (sig.Header.IsInstance ? 1 : 0);
        if (md.RelativeVirtualAddress == 0 || sig.GenericParameterCount != 0) return null;
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0) return null;
        var code = loop?.Body ?? Instructions(new Frame { Method = method, Il = body.GetILReader() },
            annotated: false, forwardSwitches: true);
        if (code == null) return null;
        string[] localTypes = body.LocalSignature.IsNil ? [] :
            m.R.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(new TypeText(m), null).ToArray();
        int locals = localTypes.Length;
        var summary = new WriteSummary();
        if (loop == null && sig.Header.IsInstance &&
            code is [{ Code: ILOpCode.Ldarg_0 }, { Code: ILOpCode.Ldfld } load, { Code: ILOpCode.Ret }])
            summary.Getter = ReadTrackedField(m, load.Operand);

        var seed = new WriteSource[locals];
        if (loop != null)
        {
            // Stable locals are extra inputs. Never seed an induction
            // variable or a per-iteration binding with its first value.
            for (int i = 0; i < locals; i++)
                if (!loop.Modified.Contains((false, i)))
                    seed[i] = WriteSource.Argument(argc + i, localTypes[i]);
            foreach (var store in code.Where(x => x.StoresLocal)) seed[store.Local] = default;
        }
        var pending = new Dictionary<int, (List<WriteSource> Values, Conditions Path, ReferenceLinks Links)>
            { [loop?.Measure.End ?? 0] = (new(seed), Conditions.Empty, ReferenceLinks.Empty) };
        foreach (var i in code)
        {
            if (!pending.Remove(i.Pc, out var state)) continue;
            var (values, path, links) = state;
            bool StoreLink(LinkStore store)
            {
                if (loop != null || store.Target.Targets is not { Count: 1 } targets ||
                    store.Value.Targets is not { Count: > 0 }) return false;
                var owner = targets.Keys.Single();
                if (owner.Created is { } allocation)
                {
                    if (!allocation.Links.ContainsKey(store.Field)) return false;
                }
                else
                {
                    if (owner is not { Argument: >= 0, Path: null, Position: null } ||
                        !IsSealed(store.Field.Owner)) return false;
                    summary.HasPublication = true;
                }
                links = links.Store(owner, store.Field, store.Value);
                summary.TrackedStores.Add(i.Pc);
                return true;
            }

            WriteTest? branch = null;
            bool Join(int pc, bool taken)
            {
                if (pc <= i.Pc) return false;
                if (loop != null && pc >= loop.Test) return true;
                var incoming = branch == null ? path :
                    path.Add(taken ? branch : branch with { Negated = !branch.Negated });
                // Only the last (fall-through) edge can take ownership of the stack.
                if (!pending.TryGetValue(pc, out var prior)) pending[pc] = (taken ? new(values) : values, incoming, links);
                else
                {
                    if (prior.Values.Count != values.Count) return false;
                    for (int j = 0; j < values.Count; j++)
                        prior.Values[j] = prior.Values[j].Merge(prior.Path, values[j], incoming);
                    pending[pc] = (prior.Values, prior.Path.Intersect(incoming),
                        prior.Links.Merge(prior.Path, links, incoming));
                }
                return true;
            }

            if (i.Argument >= 0)
            {
                if (i.Argument >= argc) return null;
                int index = i.Argument - (sig.Header.IsInstance ? 1 : 0);
                values.Add(WriteSource.Argument(i.Argument, index < 0 ? null : sig.ParameterTypes[index]));
            }
            else if (i.LoadsLocal) values.Add(values[i.Local]);
            else if (i.StoresLocal)
            {
                if (values.Count == locals) return null;
                var value = values[^1];
                string type = localTypes[i.Local];
                values[i.Local] = type is "Int32" or "UInt32" ||
                    type == "Boolean" && (value.Scalar?.Boolean == true || value.Test != null)
                    ? value : value with { Scalar = null, Test = null };
                values.RemoveAt(values.Count - 1);
            }
            else if (i.Code == ILOpCode.Dup)
            {
                if (values.Count == locals) return null;
                values.Add(values[^1]);
            }
            else if (i.Code == ILOpCode.Ret)
            {
                if (loop == null && IsSealed(sig.ReturnType) && values.Count == locals + 1)
                    summary.Return(values[^1], path, links);
                else if (loop == null)
                    summary.Return(null, path, links);
                continue;
            }
            else if (i.Code == ILOpCode.Newobj)
            {
                var call = world.Resolve(m, MetadataTokens.EntityHandle(i.Operand));
                int count = call.Sig.ParameterTypes.Length;
                if (values.Count < locals + count || NewAllocation(m, call, values) is not { } allocation)
                    return null;
                values.RemoveRange(values.Count - count, count);
                values.Add(WriteSource.Fresh(allocation));
            }
            else if (i.Code is ILOpCode.Ldloca or ILOpCode.Ldloca_s && IsImmutableArray(localTypes[i.Operand]) ||
                i.Code is ILOpCode.Ldarga or ILOpCode.Ldarga_s && i.Operand >= argc - sig.ParameterTypes.Length && IsImmutableArray(sig.ParameterTypes[i.Operand - argc + sig.ParameterTypes.Length]))
                values.Add(default);
            else if (i.Code == ILOpCode.Ldflda && values.Count > locals && IsImmutableArray(FieldTypeOf(m, i.Operand)))
                values[^1] = default;
            else if (i.Code is ILOpCode.Call or ILOpCode.Callvirt)
            {
                var call = world.Resolve(m, MetadataTokens.EntityHandle(i.Operand));
                int count = call.Sig.ParameterTypes.Length + (call.HasThis ? 1 : 0);
                int start = values.Count - count;
                if (start < locals) return null;
                WriteSource result = default;
                if (Short(call.Key) is ContractType + "Requires" or ContractType + "Ensures"
                    or ContractType + "Result" or ContractType + "OldValue" or ContractType + "Assert")
                {
                    // The Contracts facade forwards the markers to CoreLib.
                    if (call.ReferencedAssembly == "System.Diagnostics.Contracts")
                    {
                        if (!DefinedBy(call, "System.Private.CoreLib") && !DefinedBy(call, "System.Diagnostics.Contracts"))
                            return null;
                    }
                    else RequireFrameworkMember(call);
                }
                else if (ImmutableEffectFree(call)) { }
                else if (ReadsFunctionalValue(call))
                {
                    // Other reads (e.g. Length in a precondition) remain
                    // unknown. A write through an unknown result fails Add.
                    result = Short(call.Key) switch
                    {
                        ListType + "::get_Head" or ListModule + "::Head" => values[start].At(GuardValue.Constant(0)),
                        ListType + "::get_Item" => values[start].At(values[start + 1].Scalar),
                        ListModule + "::Item" => values[start + 1].At(values[start].Scalar),
                        _ => default
                    };
                }
                else
                {
                    if (!DirectHelper(call) || call.Def is not { } helper ||
                        i.Code == ILOpCode.Callvirt && Overridable(helper) ||
                        loop != null && !ReachesOnlyArguments(helper) ||
                        ReferenceEffects(helper, depth + 1) is not { } nested) return null;
                    if (!summary.Include(nested, values, start, path, links, out result, out var stores)) return null;
                    if (stores != null)
                        foreach (var store in stores)
                            if (!StoreLink(store)) return null;
                    if (nested.Getter != null && count == 1) result = summary.Load(values[start], nested.Getter, links);
                }
                values.RemoveRange(start, count);
                if (call.Sig.ReturnType != "Void") values.Add(result);
            }
            else
            {
                // No address-taking, indirect writes, argument reassignment,
                // static storage or unmodelled operations.
                if (i.Code is not (ILOpCode.Nop or ILOpCode.Tail or ILOpCode.Pop or ILOpCode.Ldnull or ILOpCode.Ldfld or ILOpCode.Stfld
                    // A string literal pushes an immutable reference. This includes
                    // the caller information appended to Zero contract checks.
                    or ILOpCode.Ldstr or >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_r8
                    or >= ILOpCode.Add and <= ILOpCode.Conv_u8
                    or >= ILOpCode.Ceq and <= ILOpCode.Clt_un
                    or >= ILOpCode.Br_s and <= ILOpCode.Switch) &&
                    // A length or primitive element load produces an unknown
                    // scalar. Neither changes storage nor exposes an address.
                    !(loop != null && i.Code is ILOpCode.Ldlen or >= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_r8))
                    return null;
                var (pops, pushes) = StackEffect(i.Code);
                if (values.Count < locals + pops) return null;
                branch = BranchGuard(i.Code, values);
                WriteSource output = default;
                if (i.Code is >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4)
                    output = new(null, GuardValue.Constant(InstructionEffects.IntegerLiteral((int)i.Code, i.Operand)));
                if (i.Code is >= ILOpCode.Ceq and <= ILOpCode.Clt_un)
                    output = new(null, Test: values[^2].Compare(InstructionSemantics.ComparisonOperator((int)i.Code), values[^1]));
                if (i.Code == ILOpCode.Ldfld && ReadTrackedField(m, i.Operand) is { } field)
                    output = summary.Load(values[^1], field, links);
                if (i.Code == ILOpCode.Stfld)
                {
                    var (layout, offset, slot) = Field(m, i.Operand);
                    if (slot.Kind == 'o')
                    {
                        if (ReadTrackedField(m, i.Operand) is not { } link ||
                            !StoreLink(new(values[^2], link, values[^1]))) return null;
                    }
                    else if (layout.IsValueType || slot.Kind != 's' && !(slot.Kind == 'l' && IsImmutableSequence(slot.Type)) || IsStruct(slot) ||
                        !summary.Add(values[^2], new(default, layout.Type, offset, slot.Bits / 8), path)) return null;
                }
                values.RemoveRange(values.Count - pops, pops);
                for (int j = 0; j < pushes; j++) values.Add(output);
            }
            if (i.SwitchTargets != null && !i.SwitchTargets.All(target => Join(target, taken: true))) return null;
            if (IlRules.DirectBranch((int)i.Code) && !Join(i.Target, taken: true)) return null;
            if (IlRules.FallsThrough((int)i.Code) && !Join(i.End, taken: false)) return null;
        }
        if (pending.Count != 0 || summary.HasPublication && !summary.ExitLinks.Publications.Any()) return null;
        return summary;
    }
}
