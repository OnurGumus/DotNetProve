// Record arrays reached through fields use the same storage as ordinary array inputs.
public static class RecordFields
{
    public struct Unit
    {
        public int At, Hp;

        // b.Units[0].CheckReceiver(b) writes the same location twice.
        [ProveFails("skipped: the struct receiver may be an element of an array field")]
        public bool CheckReceiver(Board b)
        {
            if (b.Units.Length == 0) return true;
            Hp = 1;
            b.Units[0].Hp = 2;
            return Hp == 1;
        }

        [ProveFails("skipped: the struct receiver may be an element of an array field")]
        public bool ReceiverBeforeRead(Board b)
        {
            Hp = 1;
            if (b.Units.Length != 0) b.Units[0].Hp = 2;
            return Hp == 1;
        }

        [ProveFails("skipped: the struct receiver may be an element of an array field")]
        public bool ReceiverAfterRead(Board b)
        {
            if (b.Units.Length == 0) return true;
            int before = b.Units[0].Hp;
            Hp = before ^ 1;
            return b.Units[0].Hp == before;
        }

        [Prove]
        public bool FreshBoard()
        {
            Hp = 1;
            var b = new Board();
            b.Units[0].Hp = 2;
            return Hp == 1;
        }
    }

    public struct Other { public int At, Hp; }
    public sealed class Board
    {
        public readonly Unit[] Units = new Unit[8];
        public Unit[]? Reserve;
    }

    [Prove]
    static bool MoveUnit(int i, int j, int cell, int hp)
    {
        Prove.Assume(i >= 0 && i < 8 && j >= 0 && j < 8);
        var game = new Board();
        game.Units[i] = new Unit { At = 17, Hp = hp };
        var previous = game.Units[i];
        game.Units[i].At = cell;
        return previous.At == 17 && game.Units[i].Hp == hp &&
            game.Units[j].At == (i == j ? cell : 0);
    }

    [Prove]
    static bool FieldCopy(Board b, int i, int hp)
    {
        if (i < 0 || i >= b.Units.Length) return true;
        b.Reserve = b.Units;
        b.Reserve[i].Hp = hp;
        return b.Units[i].Hp == hp;
    }

    [ProveFails("returns false")]
    static bool SharedInput(Board b, Unit[] other)
    {
        if (b.Units.Length != 1 || other.Length != 1) return true;
        b.Units[0].Hp = 5;
        other[0].Hp = 2;
        return b.Units[0].Hp == 5;
    }

    [ProveFails("null")]
    static int MissingArray(Board b) => b.Reserve!.Length;

    [Prove]
    static bool DifferentArrays(Board b, Other[] other) => !ReferenceEquals(b.Units, other);

    [Prove]
    static bool NullableArrays(Board b, Other[]? other) =>
        ReferenceEquals(b.Reserve, other) == (b.Reserve == null && other == null);

    [Prove]
    static bool JoinedArrays(Board b, Roster r, bool units)
    {
        object selected = units ? (object)b.Units : r.People;
        return ReferenceEquals(selected, r.People) == !units;
    }

    [ProveFails("returns false")]
    static bool SameTypeCanAlias(Board b, Unit[] other) => !ReferenceEquals(b.Units, other);

    public sealed class Pilot { public int Id; }
    // A non-null element annotation on a field cannot rule out unfilled slots.
    public sealed class Roster { public Pilot[] People = new Pilot[1]; }

    [Prove]
    static bool AssignPilot(int id)
    {
        var roster = new Roster();
        if (roster.People[0] != null) return false;
        roster.People[0] = new Pilot { Id = id };
        return roster.People[0]!.Id == id;
    }

    [ProveFails("null")]
    static int MissingPilot(Roster r) => r.People.Length == 1 ? r.People[0]!.Id : 0;

    [Prove]
    static bool EditBeforeStore(Pilot p)
    {
        p.Id = 3;
        var r = new Roster();
        r.People[0] = p;
        return r.People[0].Id == 3;
    }

    [ProveFails("skipped: a write to an object that may appear in an array")]
    static bool EditAfterStore(Pilot p)
    {
        var r = new Roster();
        r.People[0] = p;
        int before = p.Id;
        p.Id = 3;
        return r.People[0].Id == before;
    }

    [ProveFails("skipped: a write to an object that may appear in an array")]
    static bool EditPilot(Roster r, Pilot p)
    {
        if (r.People.Length == 0 || r.People[0] == null) return true;
        int before = r.People[0]!.Id;
        p.Id = 1;
        return r.People[0]!.Id == before;
    }

    [ProveFails("skipped: a write to an object that may appear in an array")]
    static bool EditBeforeRead(Roster r, Pilot p)
    {
        p.Id = 1;
        return r.People.Length == 0 || r.People[0] == null || r.People[0]!.Id != 1;
    }

    // A 32-bit reference takes four bytes even though a logical row needs five.
    [ProveFails("returns false")]
    static bool LongRoster(Roster r) => r.People.Length != 0x3ffffffc;
}
