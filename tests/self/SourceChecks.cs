// The PDB uses one-based UTF-16 columns, including the text we mask.
static class SourceChecks
{
    public static void Run()
    {
        string[] masked = ["(* outer (* inner *) Requires *)", "'x'", "'\\u0027'", "'\\''",
            "\"a\\\"b\"", "@\"a\"\"b\"", "$@\"a\"\"b\"", "@$\"a\"\"b\"", "\"\"\"a\"b\"\"\""];
        foreach (string text in masked)
        {
            string prefix = "let x' (y: 'a) = (*) ";
            string suffix = " Contract.Requires(true)";
            if (!FSharpText.Lines(prefix + text + suffix).SequenceEqual([prefix + new string(' ', text.Length) + suffix]))
                throw new Exception($"Wrong source columns around {text}");
        }

        string comment = "(*\r\nRequires\n*)\r";
        if (!FSharpText.Lines(comment + "x //y\n").SequenceEqual(["  ", "        ", "  ", "x    ", ""]))
            throw new Exception("Wrong line breaks in masked F# source");

        // A generated file can have long runs of comments and incomplete literals.
        string huge = "(*" + new string('a', 300_000) + "*)\"\\";
        if (FSharpText.Lines(huge)[0] != new string(' ', huge.Length))
            throw new Exception("Incomplete string lost source alignment");
    }
}
