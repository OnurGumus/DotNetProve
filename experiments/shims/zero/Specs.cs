using System.Data.Common;

sealed class ProveAttribute : System.Attribute { }

static class Checks
{
    static bool Policy(DbCommand update, DbTransaction tx, int rows) =>
        update.Calls == 1 &&
        (rows == 1 ? tx.Commits == 1 && tx.Rollbacks == 0
                   : tx.Commits == 0 && tx.Rollbacks == 1);

    [Prove]
    static bool Exact(DbCommand update, DbTransaction tx, int rows)
    {
        if (update == null || tx == null) return true;
        update.Calls = tx.Commits = tx.Rollbacks = 0;
        update.Rows = rows;
        Orders.Update(update, tx);
        return Policy(update, tx, rows);
    }

    [Prove]
    static bool TooEager(DbCommand update, DbTransaction tx, int rows)
    {
        if (update == null || tx == null) return true;
        update.Calls = tx.Commits = tx.Rollbacks = 0;
        update.Rows = rows;
        Orders.UpdateTooEagerly(update, tx);
        return Policy(update, tx, rows);
    }

    [Prove]
    static bool MissingOrder(DbCommand update, DbTransaction tx) => TooEager(update, tx, 0);
}
