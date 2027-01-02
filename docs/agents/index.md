# AI agents

Ask Codex or Claude Code to check a rule against your C# or F# project.
For a public method, the agent can write a temporary spec, run it and
show you a failing input without adding a test project to your repository.

**[Set up Codex](codex.md)** · **[Set up Claude Code](claude-code.md)** · [Try more prompts](prompts.md)

## What runs a proof?

The **[dotnet-prove skill](../../skills/dotnet-prove/SKILL.md)** gives the agent
instructions for choosing a check, writing a spec and explaining the result.
For example, it tells the agent to preserve your input range when investigating
an overflow. `dotnet prove skill` prints the folder containing those instructions.
The same folder is on the [release page](https://github.com/OnurGumus/DotNetProve/releases/latest)
as `dotnet-prove-skill.zip`. In VS Code, the
[extension](../../vscode/README.md#use-with-an-agent) brings its own server and
chat skill for trusted workspaces.

The [.NET tool](../cli.md#install-as-a-net-tool) includes two ways to run a proof.

- The **Model Context Protocol (MCP) server** gives the agent six tools.
  Your client starts the server locally with `dotnet prove mcp`. Each tool
  builds saved code and returns a structured report.
- The **command-line interface (CLI)** lets the agent run `dotnet prove`
  on a compiled assembly in a terminal. It also supports options like replay.

You can use the skill with the CLI alone, or connect the server without
installing the skill. The walkthrough below uses both the skill and MCP.

| What you want to do | How the agent runs it |
| --- | --- |
| Check a public API without keeping a spec | The agent sends the project path and spec to `prove_temporary`. |
| Run checks already in the project | `prove_project` builds saved files and checks the whole project or a named method. |
| Check whether a spec catches a wrong cutoff | [`mutate_project`](../mcp.md#check-specification-strength) tries changes in the selected implementation and reruns the unchanged specs that reach it through compiled calls. |
| Find the next proof to write | [`suggest_proof_targets`](../mcp.md#prioritize-proof-targets) ranks methods and identifies uncovered branches. |
| Find which guarantees a caller needs | [`mutate_contracts`](../mcp.md#which-guarantees-do-callers-use) withholds one `Ensures` clause at a time. |
| Draw a workflow or check a JSON policy | The [workflow prompt](prompts.md#diagram-an-order-workflow) uses the CLI with `--workflow` and reads the verdict for each rule. |
| Explore rules in an existing workflow | `discover_rules` examines the transition from a starting state. Review the candidates and verify the intended rule separately. |
| Replay a failing input or change the solver timeout | The agent can use the [CLI](../how-to/cli-cookbook.md) in a terminal with access to the compiled DLL. |

## Try a temporary proof

In an empty directory you trust, create a small C# library. Use this directory
as the server root when following the [Codex](codex.md) or
[Claude Code](claude-code.md) setup instructions. If you already connected a
scratch repository, run the command at its root.

```sh
dotnet new classlib -n Counter -o src/Counter -f net10.0
```

Replace `src/Counter/Class1.cs` with this code and save it.

```csharp
public static class Counter
{
    public static int Next(int n) => n + 1;
}
```

Start your agent in the same root directory. Begin the prompt with
`$dotnet-prove` in Codex or `/dotnet-prove` in Claude Code.

> Use prove_temporary on src/Counter/Counter.csproj. Does Counter.Next(n)
> return a value greater than n for every int? Show the spec, verdict and
> any failing input. Leave the project files unchanged.

Look for a call like the [temporary spec example](../mcp.md#check-a-temporary-spec).
The spec should call `Counter.Next(n)` directly and compare its result with `n`.
In the default unchecked build, expect **refuted** at `n = 2147483647`.
Adding one wraps to `-2147483648`. If the agent only explains the arithmetic,
ask for the tool's `checks` entry to confirm the proof ran.

## Check the fix

Change the method in your scratch project and save it.

```diff
-    public static int Next(int n) => n + 1;
+    public static long Next(int n) => (long)n + 1;
```

> Rerun the same temporary spec against the saved project. Keep every int
> in range, including the input that failed. Show the method, width and status.

Expect **proved**. Converting before addition gives the result room to grow.
This proves the result is larger. A method that adds two would pass too.
[Check an exact increment](../tutorial/fix-the-counter.md#would-adding-two-pass)
if callers depend on it.

The server cleans up its temporary project. To keep a check in CI, put the
spec in a [proof project](../how-to/index.md#set-up-a-proof-project) and run
`prove_project` or the [CLI](../how-to/cli-cookbook.md#check-the-assembly-in-ci).
If a tool returns no matching check, [diagnose the missing result](../how-to/troubleshooting.md).

## Use it by default in a project

To encourage the agent to use DotNetProve without being asked, add this to a
project's `AGENTS.md` or `CLAUDE.md`:

> Use the dotnet-prove skill for C# or F# changes involving arithmetic
> bounds, business invariants, race conditions, deadlocks or equivalent implementations. Preserve
> the intended input domain and report any checks that remain unresolved.
