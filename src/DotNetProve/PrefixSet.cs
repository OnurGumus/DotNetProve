using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    void CheckPrefixSet(string type, State st, Frame f, int pc)
    {
        var args = st.Stack;
        if (!f.Root || f.Method != _self || f.ArgSlots.Length != 0 || f.NoAlloc || f.TypedThrows ||
            f.Regions.Length != 0 || f.Pass != null || _quiet != 0 || args.Count != 6 ||
            Instructions(f, false)?.Where(x => x.Code != Nop).ToArray() is not [{ Code: Ldstr }, { Code: Ldstr }, { Code: Ldstr },
                var a, var b, var n, { Code: System.Reflection.Metadata.ILOpCode.Call }, { Code: Ret }] ||
            TextOf(args[0]) is not string add || TextOf(args[1]) is not string exact || TextOf(args[2]) is not string prefix ||
            IntLiteral(a) is not (>= 0 and int first) || IntLiteral(b) is not (<= 65535 and int last) ||
            first > last || IntLiteral(n) is not (>= 1 and int maxLength))
            throw new Unsupported("use PrefixSet alone with literal operation names, ordered characters and positive maximum length");
        args.Clear();

        var tree = new PrefixTree(this, type);
        var insert = tree.Operation(add, "Void");
        var contains = tree.Operation(exact, "Boolean");
        var startsWith = tree.Operation(prefix, "Boolean");
        var find = tree.Lookup(contains);
        if (find != tree.Lookup(startsWith))
            throw new Unsupported("prefix set queries must use the same traversal");
        var write = tree.Walk(insert, insert: true);
        var read = tree.Walk(find, insert: false);

        void Check(Cond condition, string why) => Oblige(st, condition, "prefix set: " + why, f.Method, pc);
        Cond And(Cond x, Cond y) => _s.And(x, y);
        Cond Or(Cond x, Cond y) => _s.Or(x, y);
        Cond Not(Cond x) => _s.Not(x);
        Cond Same(Cond x, Cond y) => _s.Compare("=", _s.FromCond(x), _s.FromCond(y));
        Val Number(int x) => Smt.Const((uint)x, 32);
        Cond Legal(Val c) => And(_s.Compare("bvule", Number(first), c), _s.Compare("bvule", c, Number(last)));
        Val Slot(Val c, int offset) => _s.Binary("bvsub", c, Number(offset));

        // The cursor starts at zero and ranges up to Length. Both walks
        // consume one character at a time and stop on equality (or a miss).
        var length = _s.Fresh("key_length", 32);
        var pos = _s.Fresh("key_pos", 32);
        var running = And(_s.Compare("bvule", length, Number(maxLength)), _s.Compare("bvult", pos, length));
        var next = _s.Binary("bvadd", pos, Number(1));
        Check(Or(Not(running), And(_s.Compare("bvsgt", next, pos), _s.Compare("bvule", next, length))),
            "string cursor can wrap or overrun the input");

        // Induction on remaining characters. For an arbitrary nonempty
        // probe q the path exists iff some inserted word begins with q,
        // and its terminal bit is set iff q itself has been inserted.
        // The constructor establishes both facts with null edges. Walk
        // checked the frame: only the selected slot can change, a new
        // subtree starts empty and we know if an existing one is replaced.
        var w = _s.Fresh("insert_char", 32);
        var q = _s.Fresh("probe_char", 32);
        var dst = Slot(w, write.Offset);
        var src = Slot(q, read.Offset);
        var capacity = Number(tree.Capacity);
        Check(Or(Not(Legal(w)), _s.Compare("bvult", dst, capacity)), "insert index out of bounds");
        Check(Or(Not(Legal(q)), _s.Compare("bvult", src, capacity)), "lookup index out of bounds");
        var domain = And(Legal(w), Legal(q));
        var selected = _s.Compare("=", src, dst);
        var equalHead = _s.Compare("=", q, w);
        Check(Or(Not(domain), Same(selected, equalHead)), "lookup and insert disagree on character slots");

        // If the probe ends here, following the selected edge suffices
        // for a prefix. If the insertion ends here, only the terminal
        // bit can change. For two longer strings apply the hypothesis to
        // the tails. Their equality and prefix relation can be arbitrary.
        Cond Flag(string name) => _s.FreshBool("trie_" + name);
        var probeEnds = maxLength == 1 ? Cond.True : Flag("probe_end");
        var wordEnds = maxLength == 1 ? Cond.True : Flag("word_end");
        var longer = Not(Or(probeEnds, wordEnds));
        var sameTail = Flag("equal_tail");
        var prefixTail = Flag("prefix_tail");
        var oldPath = Flag("path");
        var oldWord = Flag("member");
        var finish = And(probeEnds, wordEnds);
        var marks = write.Marks ? Cond.True : Cond.False;
        // A replacement loses every old observation below this edge.
        var kept = write.Replaces ? Not(selected) : Cond.True;
        var afterPath = Or(And(kept, oldPath), And(selected, Or(probeEnds, And(Not(wordEnds), prefixTail))));
        var afterWord = Or(And(selected, And(finish, marks)),
            Or(And(And(kept, oldWord), Not(And(selected, finish))), And(selected, And(longer, sameTail))));
        var isPrefix = And(equalHead, Or(probeEnds, And(longer, prefixTail)));
        var isEqual = And(equalHead, Or(finish, And(longer, sameTail)));
        Check(Or(Not(domain), Same(afterPath, Or(oldPath, isPrefix))), "insert changes the wrong prefixes");
        Check(Or(Not(domain), Same(afterWord, Or(oldWord, isEqual))), "insert does not preserve exact membership");

        // Reads make no changes, so these cases close the induction on
        // histories. A proper prefix requires a word of at least length 2.
        void Query(bool found, bool word, string state)
        {
            if (tree.Observe(contains, found, word) != word)
                Check(Cond.False, exact + " gives the wrong answer for " + state);
            if (tree.Observe(startsWith, found, word) != found)
                Check(Cond.False, prefix + " gives the wrong answer for " + state);
        }
        Query(false, false, "a missing path");
        Query(true, true, "an inserted word");
        if (maxLength >= 2) Query(true, false, "a proper prefix that was never inserted");
    }
}
