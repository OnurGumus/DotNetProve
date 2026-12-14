using System.Data.Common;

sealed class ProveAttribute : System.Attribute { }

sealed class UpdateCommand : DbCommand { }

static class Checks
{
    static bool Policy(DbCommand update, DbTransaction tx, int rows) =>
        update.Calls == 1 &&
        (rows == 1 ? tx.Commits == 1 && tx.Rollbacks == 0
                   : tx.Commits == 0 && tx.Rollbacks == 1);

    [Prove]
    static bool Exact(int rows)
    {
        var update = new UpdateCommand { Rows = rows };
        var tx = new DbTransaction();
        Orders.Update(update, tx);
        return Policy(update, tx, rows);
    }

    [Prove]
    static bool TooEager(int rows)
    {
        var update = new UpdateCommand { Rows = rows };
        var tx = new DbTransaction();
        Orders.UpdateTooEagerly(update, tx);
        return Policy(update, tx, rows);
    }

    [Prove]
    static bool MissingOrder() => TooEager(0);
}
