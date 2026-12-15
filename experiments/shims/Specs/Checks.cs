using Microsoft.EntityFrameworkCore;

sealed class SaveProbe : DbContext
{
    public int NextResult;
    public int SaveCalls;

    public override int SaveChanges()
    {
        SaveCalls++;
        return NextResult;
    }
}

static class Checks
{
    [Prove]
    static bool SavePolicy(bool authorized, int entries)
    {
        var db = new SaveProbe { NextResult = entries };
        bool saved = Orders.TrySave(db, authorized);
        return saved == (authorized && entries > 0)
            && db.SaveCalls == (authorized ? 1 : 0);
    }

    [Prove]
    static bool ResultOnly(bool authorized, int entries)
    {
        var db = new SaveProbe { NextResult = entries };
        return Orders.TrySaveTooEarly(db, authorized) == (authorized && entries > 0);
    }

    [Prove]
    static bool LateAuthorization(bool authorized, int entries)
    {
        var db = new SaveProbe { NextResult = entries };
        bool saved = Orders.TrySaveTooEarly(db, authorized);
        return saved == (authorized && entries > 0)
            && db.SaveCalls == (authorized ? 1 : 0);
    }

    // Exercise the virtual call with the real EF base class and no database.
    static void Main()
    {
        var db = new SaveProbe { NextResult = 1 };
        bool saved = Orders.TrySaveTooEarly(db, false);
        System.Console.WriteLine($"Unauthorized call with real EF base and SaveProbe returned {saved}, SaveChanges calls = {db.SaveCalls}");
        if (saved || db.SaveCalls != 1)
            throw new System.Exception("Expected one unauthorized save request.");
    }
}
