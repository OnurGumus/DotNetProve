using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // Look for a count and a dictionary indexed by an element and its
    // partner. Both subtraction from a fixed target and XOR are involutions:
    // applying the operation twice returns the original key.
    Dictionary<int, Loop>? MatchingScan(Frame f, Val[] args)
    {
        if (Bound != null || _prefixTables.Count == 0 || _frequencies.Count == 0 ||
            !f.LocalSlots.Any(s => s.Type == IndexMap) || f.ArgRegion.Any(r => r >= 0) ||
            Instructions(f, true, forwardSwitches: true) is not { } code || code.Any(x => x.SwitchTargets != null))
            return null;

        bool Step(Instruction x)
        {
            if (x.Code is Ldloca or Ldloca_s)
                return (uint)x.Local < f.LocalSlots.Length && f.LocalSlots[x.Local] == ScalarSlot("Int32");
            if (x.Code == ILOpCode.Pop) return true;
            if (x.Code != Callvirt || x.Call is not (DictionaryType + "::TryGetValue(!0,!1&)Boolean" or
                DictionaryType + "::set_Item(!0,!1)Void")) return false;
            RequireFrameworkMember(world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand)));
            return true;
        }

        if (ReadOnlyScan(code, Step) is not { } scan) return null;
        var (loop, t, b) = scan;
        if (!CountedLoop(f, code, code.IndexOf(loop.Measure), code[b], out int down) || down >= 0 ||
            b != t + 4 || code[t + 1].Argument < 0 || code[t + 2].Code != Ldlen || code[t + 3].Code != Conv_i4 ||
            code.Skip(b + 1).ToArray() is not [{ LoadsLocal: true } result, { Code: Ret }] ||
            loop.Modified.Any(x => x.Arg || (uint)x.Slot >= f.LocalSlots.Length ||
                f.LocalSlots[x.Slot] != ScalarSlot("Int32") && f.LocalSlots[x.Slot] != SlotOf("Boolean")) ||
            !loop.Modified.Contains((false, result.Local)) ||
            loop.Body.Where(x => x.Code != Nop).ToArray() is not [var input, { LoadsLocal: true } index, { Code: Ldelem_i4 },
                { StoresLocal: true } value, var target, { LoadsLocal: true } item, var op,
                { StoresLocal: true }, ..] ||
            loop.Body.FirstOrDefault(x => x.LoadsLocal && (uint)x.Local < f.LocalSlots.Length &&
                f.LocalSlots[x.Local].Type == IndexMap) is not { } map ||
            input.Argument != code[t + 1].Argument || index.Local != code[t].Local ||
            f.ArgSlots[input.Argument].Elem != "Int32" || args[input.Argument].Span is not { } src ||
            value.Local != item.Local ||
            target.Argument < 0 || f.ArgSlots[target.Argument] != ScalarSlot("Int32") ||
            f.LocalSlots[map.Local].Type != IndexMap || f.LocalRegion[index.Local] >= 0 ||
            f.LocalRegion[result.Local] >= 0 || f.LocalRegion[map.Local] >= 0) return null;

        string? operation = PartnerOperation(op.Code);
        if (operation == null) return null;
        var probe = new IndexScan(input.Argument, index.Local, map.Local, true, target.Argument, operation);
        bool Applicable(State entry) => CanInfer(probe, entry) && UnchangedPrefix(entry, src) != null;
        // This key cannot be read by the implementation. Checking entry
        // and preservation for it proves the relation for every key.
        var arbitrary = _s.Fresh($"matchKey{_matchingKeys++}", 32);
        Val Generate(LoopFacts facts) => MatchingFacts(facts, probe, result.Local, arbitrary);
        return new() { [loop.Cut] = InferReadOnly(loop, new(Generate,
            Applicable: Applicable, CollectionDestinations: [new(map.Local, true)])) };
    }

    int _matchingKeys;

    Val MatchingFacts(LoopFacts facts, IndexScan scan, int counter, Val arbitrary)
    {
        _hasRollingPrefix = true;
        var head = facts.Head;
        var src = head.Args[scan.Array].Span!;
        var totals = UnchangedPrefix(facts.Entry, src)!.Table;
        Val i = head.Locals[scan.Cursor], pairs = head.Locals[counter];
        Val remaining = CounterFacts(facts, i, src.Length, -1);
        string version = head.Mem[head.Locals[scan.Map].Table!.Region];
        Val size = TableCount(version);
        Cond Eq(Val a, Val b) => _s.Compare("=", a, b);
        Val Partner(Val x) => _s.Binary(scan.Operation!, head.Args[scan.Operand], x);

        facts.Add(_s.Compare("bvule", size, i));
        facts.Add(_s.Compare("bvule", pairs, i));
        facts.Add(_s.Compare("bvult", i, totals.Length));
        facts.Add(Eq(pairs, facts.At(head, totals, i)));

        // With distinct partners only the surplus can still be waiting.
        // At a fixed point only the parity of the frequency matters.
        void CheckKey(Val key)
        {
            Val other = Partner(key);
            Val a = OccurrenceStep(facts, facts.Entry, src, i, key);
            Val b = OccurrenceStep(facts, facts.Entry, src, i, other);
            Val surplus = _s.Ite(_s.Compare("bvugt", a, b), _s.Binary("bvsub", a, b), ZeroIndex);
            Val expected = _s.Ite(Eq(key, other), _s.Binary("bvand", a, OneIndex), surplus);
            var (found, stored) = IntegerEntry(head, version, key);
            Val actual = _s.Ite(found, stored, ZeroIndex);
            facts.Add(Eq(actual, expected));
        }

        CheckKey(arbitrary);
        if (facts.Assuming)
        {
            _inferredOrderState.Add(version);
            _inferredOrderState.Add(size.Smt);
            Val value = facts.At(facts.Entry, src, i);
            CheckKey(value);
            CheckKey(Partner(value));
        }
        return remaining;
    }
}
