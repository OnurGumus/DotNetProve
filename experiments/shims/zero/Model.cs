namespace System.Data.Common;

public abstract class DbCommand
{
    public int Rows;
    public int Calls;
    public int ExecuteNonQuery() { Calls++; return Rows; }
}

public sealed class DbTransaction
{
    public int Commits;
    public int Rollbacks;
    public void Commit() => Commits++;
    public void Rollback() => Rollbacks++;
}
