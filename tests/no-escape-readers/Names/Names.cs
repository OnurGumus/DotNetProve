using System.Data.Common;

// A .NET Standard library names DbDataReader through the netstandard facade.
public static class Names
{
    public static string First(DbDataReader reader) => reader.GetString(0);
}
