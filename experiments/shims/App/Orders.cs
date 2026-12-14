using Microsoft.EntityFrameworkCore;

public static class Orders
{
    public static bool TrySave(DbContext db, bool authorized)
    {
        if (!authorized) return false;
        return db.SaveChanges() > 0;
    }

    // Same return value, but checks permission after requesting the write.
    public static bool TrySaveTooEarly(DbContext db, bool authorized)
    {
        int saved = db.SaveChanges();
        return authorized && saved > 0;
    }
}
