// A setter is an unmarked helper that writes through its receiver. The caller
// may use one exactly where it could write the field itself.
public static class Setters
{
    sealed class Point
    {
        int level;
        public int X { get; set; }
        public int Y { get; set; }
        public int Fixed { get; init; }
        public int Level { get => level; set => level = value < 0 ? 0 : value; }
        public void Reset() { X = 0; Y = 0; }

        [CheckOwnership]
        public int SetOwn() { X = 1; return X; }
    }

    sealed class Segment
    {
        public Point Start;
        public int StartX { set => Start.X = value; }
    }

    static int Sum([Borrowed] Point p) => p.X + p.Y;

    [return: BorrowedFrom(nameof(p))]
    static Point View([Borrowed] Point p) => p;

    static void Copy(Point from, Point to) => to.X = from.X;

    static Point Make() => new Point { X = 3 };

    // Proves: each receiver is new, owned or an exclusive loan.
    static int FreshSetter([Borrowed] Point s)
    {
        var c = new Point { X = 10, Y = 1 };
        return Sum(c);
    }

    static int FreshFromBorrowed([Borrowed] Point s)
    {
        var c = new Point { X = 10, Y = s.Y, Fixed = 2, Level = s.X };
        c.X = 4;
        return Sum(c) + Sum(s);
    }

    static int FreshInLoop([Borrowed] Point s, int count)
    {
        int last = 0;
        while (count > 0)
        {
            var c = new Point { X = count };
            last = Sum(c);
            count--;
        }
        return last;
    }

    static int FreshMethod([Borrowed] Point s)
    {
        var c = new Point { X = 10 };
        c.Reset();
        Copy(s, c);
        return Sum(c);
    }

    static void SetOwned([Owned] Point p) => p.X = 1;

    static void SetLoan([BorrowedMut] Point p) => p.X = 1;

    // An object from an unmarked helper has no owner to check. The tracked
    // one beside it must not add a requirement to the same setter.
    static int FreshAndUntracked([Borrowed] Point s)
    {
        var other = Make();
        other.X = 1;
        var c = new Point { X = 2 };
        return c.X;
    }

    // Skipped: the untracked object may be both arguments. An earlier call
    // with two new objects must not vouch for this one.
    static int WriteBoth(Point a, Point b)
    {
        a.X = 1;
        var view = View(a);
        b.X = 2;
        return view.X;
    }

    static int SeparateArguments([Borrowed] Point s) => WriteBoth(new Point(), new Point());

    static int SameUntracked([Borrowed] Point s)
    {
        WriteBoth(new Point(), new Point());
        var other = Make();
        return WriteBoth(other, other);
    }

    // Fails: here the alias is known.
    static int SameTracked([Borrowed] Point s)
    {
        var c = new Point();
        return WriteBoth(c, c);
    }

    // Fails: each receiver is, or may be, a shared borrow.
    static void SetBorrowed([Borrowed] Point s) => s.X = 1;

    static int SetBorrowedAfterFresh([Borrowed] Point s)
    {
        var c = new Point { X = 10 };
        s.X = 1;
        return Sum(c);
    }

    static int SetUnmarked([Borrowed] Point s, Point possibleAlias)
    {
        possibleAlias.X = 1;
        return s.X;
    }

    static void SetEither([Borrowed] Point s, bool fresh)
    {
        var c = fresh ? new Point() : s;
        c.X = 1;
    }

    static void ResetBorrowed([Borrowed] Point s) => s.Reset();

    static void CopyToBorrowed([Borrowed] Point s) => Copy(new Point(), s);

    static void SetView([Owned] Point p) => View(p).X = 1;

    // The receiver is exclusive, but its field is not marked [Owned].
    static void SetChild([BorrowedMut] Segment s) => s.StartX = 1;

    // Fails: the write ends the view, and one object is both arguments.
    static int StaleView([Borrowed] Point s)
    {
        var c = new Point { X = 1 };
        var view = View(c);
        c.X = 2;
        return view.X;
    }

    static void CopyToSelf([Owned] Point p) => Copy(p, p);

    static int SetAfterMove([Owned] Point p)
    {
        SetOwned(p);
        p.X = 1;
        return 0;
    }
}
