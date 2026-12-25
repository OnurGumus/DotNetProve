using Microsoft.Extensions.Configuration;

static class Program
{
    static void Main() { }

    [AssumeBorrowedReceiver(typeof(IConfiguration), "get_Item", typeof(string))]
    static string? ReadRetries([Borrowed] IConfiguration config) => config["Api:Retries"];

    [AssumeBorrowedReceiver(typeof(IConfiguration), "get_Item", typeof(string))]
    static void WriteRetries([Borrowed] IConfiguration config) => config["Api:Retries"] = "9";

    static string? UntrustedRead([Borrowed] IConfiguration config) => config["Api:Retries"];
}
