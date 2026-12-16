# Set up Codex

Use the Codex CLI and the [.NET tool](../cli.md#install-as-a-net-tool)
on the same machine. The commands below use Bash or Zsh. For a first run,
[create the scratch counter](index.md#try-a-temporary-proof) and work from
the directory that contains `src/Counter`.

## Install the skill

Run `dotnet prove skill` to locate the bundled instructions. Copy the
whole folder so Codex can also read the C# and F# examples.
If you already have a custom skill or a symlink named `dotnet-prove`,
review it before copying over it.

```sh
mkdir -p "$HOME/.agents/skills"
cp -R "$(dotnet prove skill)" "$HOME/.agents/skills/"
```

The [personal skill](https://developers.openai.com/codex/skills) is available across projects.
Refresh the copy after upgrading DotNetProve.

## Connect the server

Choose a **trusted** repository. The server builds saved projects, and
their build steps can run code with your permissions. Run these commands
from the directory you want the server to use as its root.

```sh
codex mcp add dotnet-prove -- dotnet prove mcp --root "$PWD"
codex mcp get dotnet-prove
```

Check the absolute path in the [Codex MCP configuration](https://developers.openai.com/codex/mcp).
The command records that directory. Opening another repository in Codex
doesn't move the server root. For a second project, use a distinct server
name and its own trusted root.
Codex starts the server when it connects.

## Verify the connection

Start a new Codex session in that directory. Try this prompt with the
[scratch counter](index.md#try-a-temporary-proof).

> $dotnet-prove Use prove_temporary on src/Counter/Counter.csproj.
> Does Counter.Next(n) always return a larger value for every int?
> Show the spec, tool result and failing input. Leave the files unchanged.

Look for `refuted` and `n = 2147483647`. [Fix the counter and rerun](index.md#check-the-fix)
to see `proved`. If Codex cannot find the skill, check for
`~/.agents/skills/dotnet-prove/SKILL.md`. If the skill loads but the
tool is missing, [check the MCP connection](../mcp.md#connect-a-client).

For a project with existing checks, try the [prompt cookbook](prompts.md).
