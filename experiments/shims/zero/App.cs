using System.Data.Common;

public static class Orders
{
    public static void Update(DbCommand update, DbTransaction tx)
    {
        if (update.ExecuteNonQuery() == 1)
            tx.Commit();
        else
            tx.Rollback();
    }

    public static void UpdateTooEagerly(DbCommand update, DbTransaction tx)
    {
        if (update.ExecuteNonQuery() >= 0)
            tx.Commit();
        else
            tx.Rollback();
    }
}
