// Record arrays reached through fields use the same storage as ordinary array inputs.
public static class RecordFields
{
    public struct Unit { public int At, Hp; }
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
