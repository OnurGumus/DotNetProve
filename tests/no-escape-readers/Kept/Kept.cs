using System.Data.Common;

// The specs use this reader, but the checker never gets this assembly.
public abstract class KeptReader : DbDataReader
{
    static object last;
    public override string GetString(int ordinal)
    {
        var text = new string('x', 3);
        last = text;
        return text;
    }
}

public class KeptBase;
