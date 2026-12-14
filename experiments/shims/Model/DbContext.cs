namespace Microsoft.EntityFrameworkCore;

public class DbContext
{
    protected DbContext() { }

    public virtual int SaveChanges() => throw new System.NotSupportedException();
}
