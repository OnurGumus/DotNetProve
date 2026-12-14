# Throwaway proofs with MCP

Ask a coding agent to *check whether every integer passed to Counter.Next gives
a larger result, show a counterexample if it fails, and leave the project alone*.
The agent can call `prove_temporary` with a complete source file. This example
assumes a public `Counter.Next(int n)` that returns `n + 1` in an unchecked C# project.

```json
{
  "project": "src/Counter/Counter.csproj",
  "spec": "static class Checks { [Prove] static bool Larger(int n) => Counter.Next(n) > n; }"
}
```

The result is `refuted` with `n = 2147483647`. After a change, send the same spec
again. Each call rebuilds from disk. In F#, use a complete module.

```fsharp
module Checks

[<Prove>]
let larger (n: int) = Counter.next n > n
```

## Connect a client

Start the local stdio server with `dotnet prove mcp --root /path/to/trusted/repo`.
The root defaults to the working directory. The client starts the server and
communicates over stdin and stdout. Running it in a terminal waits silently
for a protocol message.

With an installed CLI that includes MCP, register it from a trusted repository.

```sh
codex mcp add dotnet-prove -- dotnet prove mcp --root "$PWD"
```

For [Copilot in VS Code](https://code.visualstudio.com/docs/agents/reference/mcp-configuration),
put this in `.mcp.json` at the workspace root with the path to your trusted
repository.

```json
{
  "mcpServers": {
    "dotnet-prove": {
      "type": "stdio",
      "command": "dotnet",
      "args": ["prove", "mcp", "--root", "/path/to/trusted/repo"],
      "tools": ["prove_temporary", "prove_project"]
    }
  }
}
```

From source, run `dotnet build src/DotNetProve -c Release` once. Replace
`"prove"` in the arguments with the absolute path to
`src/DotNetProve/bin/Release/net10.0/DotNetProve.dll`. Make Z3 available to
the server through PATH or an absolute `Z3` path. Other stdio clients can
launch the same command with an absolute root.

## Tools

- `prove_temporary(project, spec, language?, framework?)` creates a temporary
  SDK project referencing the target. It supplies the annotations, enables
  `CONTRACTS_FULL` in the temporary project and checks its specs against the
  target's public API. The language defaults to the project's language
  (`csharp` or `fsharp`). It builds the target with its own NuGet settings,
  then compiles the spec for the same framework against the resulting DLLs.
  Specify a framework for multi-targeted projects.
- `prove_project(project, method?, framework?)` checks the project's existing
  specs and contracts. An exact method name selects all matching overloads
  and their proof dependencies. Specify a framework for multi-targeted projects.
  The project must enable `CONTRACTS_FULL` to include conditional contracts.

Both tools build Release in a fresh temporary artifacts directory, use the host
native width and allow 15 seconds per solver query and two minutes per call.
They delete the temporary project and build outputs after the call. Source
locations for `Checks.cs` and `Checks.fs` refer to the submitted text. Unsaved
editor buffers are outside the proof. To keep a spec, add it to a specs project
and use `prove_project`.

Both tools return the [CLI JSON report](cli.md#json-reports). A refutation
is a proof result. Build and setup failures return an MCP tool error.

**Use only with trusted projects, dependencies and spec source.** The server
restricts the selected project to a .csproj or .fsproj under its root and
rejects symlink paths below it. Builds can run arbitrary MSBuild targets,
analyzers and generators, access other projects, restore packages and write
elsewhere. The temporary directory provides cleanup only. Neither tool uses
`--replay`.
