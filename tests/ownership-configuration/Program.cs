using System.Collections.Generic;
using System.Drawing;
using System.Net.Http;
using Microsoft.Extensions.Configuration;
using Microsoft.Extensions.FileProviders;

static class Program
{
    static void Main() => ReadRetries(Settings.Create());

    static void BorrowServices([Borrowed] List<HttpClient> clients, [Borrowed] IFileProvider files) { }
    static void BorrowPoints([Borrowed] Point[] points) { }

    [return: Owned]
    static System.Text.Json.JsonDocument TakeDocument([Owned] object value) =>
        (System.Text.Json.JsonDocument)value;

    [AssumeBorrowedReceiver(typeof(IConfiguration), "get_Item", typeof(string))]
    static string? ReadRetries([Borrowed] IConfiguration config) => config["Api:Retries"];

    [AssumeBorrowedReceiver(typeof(IConfiguration), "get_Item", typeof(string))]
    static void WriteRetries([Borrowed] IConfiguration config) => config["Api:Retries"] = "9";

    static string? UntrustedRead([Borrowed] IConfiguration config) => config["Api:Retries"];
}
