using Microsoft.Extensions.Configuration;

public static class Settings
{
    // Only this library references the implementation assembly. The app
    // and this library reference different versions of the interface.
    public static IConfiguration Create() => new ConfigurationBuilder().Build();
}
