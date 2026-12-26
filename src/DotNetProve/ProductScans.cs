using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // One pair of functions per input snapshot. A prefix ending at k also
    // suggests a slot to follow through later stores. The slot is a hint,
    // never a restriction on the inputs or on the code that may write it.
    sealed class Products(int id)
    {
        public readonly string Left = "left_product_" + id, Right = "right_product_" + id;
        public Val? Position;
    }

    readonly Dictionary<(SpanV, string), Products> _products = new();

    Products ProductsOf(State entry, SpanV src)
    {
        var key = (src, MemoryVersion(entry.Mem, src.Mem));
        if (_products.TryGetValue(key, out var model)) return model;
        model = new(_products.Count);
        _products.Add(key, model);
        RequireExactWitness("running products");
        foreach (var name in new[] { model.Left, model.Right })
        {
            _s.Defs.Append($"(declare-fun {name} ((_ BitVec 32)) (_ BitVec 32))\n");
            _inferredOrderState.Add(name);
        }
        return model;
    }

    Dictionary<int, Loop>? ProductScans(Frame f, List<Instruction> code)
    {
        if (!code.Any(x => x.Code is Mul or Mul_ovf)) return null;
        Dictionary<int, Loop>? loops = null;
        foreach (var back in code.Where(x => x.Code is Blt or Blt_s or Bgt or Bgt_s && x.Target < x.Pc))
        {
            int h = code.FindIndex(x => x.Pc == back.Target);
            if (h < 1 || code[h - 1] is not { Code: Br or Br_s } enter ||
                code.Any(x => (x.Pc < back.Target || x.Pc >= back.End) &&
                    ControlFlow.EntersLoop(x.Target, back.Target, enter.Target, back.End))) continue;
            int t = code.FindIndex(x => x.Pc == enter.Target);
            int b = code.IndexOf(back);
            if (t <= h || t + 2 > b || !code[t].LoadsLocal) continue;
            int cursor = code[t].Local;
            bool reverse = back.Code is Bgt or Bgt_s;
            var loop = new Loop(back.Target, enter, enter.Target, back.End, -1);
            loop.Body.AddRange(code.GetRange(h, t - h));
            if (!ArrayLoopBody(loop.Body, loop.Test, allowMultiply: true)) continue;
            foreach (var x in loop.Body.Where(x => x.StoresLocal)) loop.Modified.Add((false, x.Local));
            if (!WritesOnlyInt32Locals(f, loop) || loop.Modified.Count != 2 ||
                !loop.Modified.Contains((false, cursor))) continue;
            int acc = loop.Modified.Single(x => x.Slot != cursor).Slot;
            // Locate product = product * source[cursor]. Let induction
            // check initialization, strides, store order and all other writes.
            int store = loop.Body.FindIndex(x => x.StoresLocal && x.Local == acc);
            if (store < 5 || loop.Body[store - 1].Code is not (Mul or Mul_ovf) ||
                loop.Body[store - 2].Code != Ldelem_i4 ||
                !loop.Body[store - 3].LoadsLocal || loop.Body[store - 3].Local != cursor ||
                !loop.Body[store - 5].LoadsLocal || loop.Body[store - 5].Local != acc) continue;
            int source = loop.Body[store - 4].Argument;
            if (source < 0 || f.ArgSlots[source].Elem != "Int32") continue;

            int limit = code[t + 1].Argument;
            int? dest = null;
            if (loop.Body.Any(x => x.Code == Stelem_i4))
            {
                if (_products.Count == 0 || !CountedLoop(f, code, h - 1, back, out _) ||
                    !reverse && (b != t + 4 || limit != source || code[t + 2].Code != Ldlen || code[t + 3].Code != Conv_i4))
                    continue;
                var buffers = loop.Body.Where(x => x.LoadsLocal && f.LocalSlots[x.Local].Elem == "Int32")
                    .Select(x => x.Local).Distinct().ToList();
                if (buffers is not [var buffer]) continue;
                dest = buffer;
            }
            else if (b != t + 2 || limit < 0 || f.ArgSlots[limit] != ScalarSlot("Int32")) continue;

            var candidate = ProductScan(source, cursor, acc, reverse, limit, dest);
            (loops ??= new())[loop.Cut] = InferReadOnly(loop, candidate);
        }
        return loops;
    }

    Inference ProductScan(int source, int cursor, int acc, bool reverse, int limit, int? dest)
    {
        bool Applicable(State st)
        {
            if (WholeArray(st.Args[source]) is not int input || Smt.NullOf(st.Args[source]).K != false) return false;
            if (dest is not int d) return true;
            return WholeArray(st.Locals[d]) is int output && input != output &&
                Smt.NullOf(st.Locals[d]).K == false &&
                _products.TryGetValue((st.Args[source].Span!, MemoryVersion(st.Mem, input)), out var model) &&
                model.Position != null;
        }

        void Observe(LoopFacts facts)
        {
            if (dest == null && !reverse)
                ProductsOf(facts.Entry, facts.Entry.Args[source].Span!).Position = facts.Entry.Args[limit];
        }

        Val Generate(LoopFacts facts)
        {
            _hasRollingPrefix = true;
            Observe(facts);
            var head = facts.Head;
            var src = head.Args[source].Span!;
            var model = ProductsOf(facts.Entry, src);
            Val i = head.Locals[cursor], n = src.Length;
            Val bound = dest == null ? head.Args[limit] : reverse ? ZeroIndex : n;
            Val lo = reverse ? bound : ZeroIndex, hi = reverse ? n : bound;
            facts.Add(_s.Compare("bvule", hi, n));
            facts.Add(_s.Compare("bvule", lo, i));
            facts.Add(_s.Compare("bvule", i, hi));

            Val Product(Val at, bool backwards) => _s.Ite(_s.Compare("=", at, backwards ? n : ZeroIndex),
                OneIndex, _s.Name($"({(backwards ? model.Right : model.Left)} {at.Smt})", 32));
            Val current = Product(i, reverse);
            facts.Add(_s.Compare("=", head.Locals[acc], current));
            // Instantiate only the defining equation for a nonempty step.
            // The actual multiply, index and store must preserve the invariant.
            if (facts.Assuming)
            {
                Val next = _s.Binary(reverse ? "bvsub" : "bvadd", i, OneIndex);
                Val factor = facts.At(facts.Entry, src, reverse ? next : i);
                facts.Add(_s.Or(_s.Compare("=", i, reverse ? ZeroIndex : n),
                    _s.Compare("=", Product(next, reverse), _s.Binary("bvmul", current, factor))));
            }
            if (dest is int d)
            {
                var dst = head.Locals[d].Span!;
                Val k = model.Position!;
                facts.Add(_s.Compare("=", dst.Length, n));
                facts.Add(_s.Compare("bvult", k, n));
                Cond pending = _s.Compare("bvule", i, k);
                Val saved = Product(k, false), slot = facts.At(head, dst, k);
                if (reverse)
                {
                    Val after = Product(_s.Binary("bvadd", k, OneIndex), true);
                    facts.Add(_s.Compare("=", slot, _s.Ite(pending, _s.Binary("bvmul", saved, after), saved)));
                }
                else facts.Add(_s.Or(pending, _s.Compare("=", slot, saved)));
            }
            return _s.Resize(_s.Binary("bvsub", reverse ? i : hi, reverse ? lo : i), 64, false);
        }

        return new(Generate, dest, Applicable, LocalDestination: true, ReadOnly: dest == null, Replay: Observe);
    }
}
