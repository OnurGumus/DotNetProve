# Tutorial

Can adding one to a counter ever make it smaller? You'll write a contract,
find the input that breaks it and change the implementation so every
nonnegative 32-bit input still works.

1. [Find the overflow](find-the-overflow.md). Ask for a larger result and inspect the failing input.
2. [Fix the counter](fix-the-counter.md). Keep the same inputs, then ask for exactly one more.

## Set up a scratch project

Install the [.NET 10 SDK](https://dotnet.microsoft.com/download/dotnet/10.0)
or newer. In an empty directory, run **one** of these commands.

| Language | Command | File to replace |
| --- | --- | --- |
| C# | `dotnet new classlib -n Counter -f net10.0` | `Counter/Class1.cs` |
| F# | `dotnet new classlib -lang F# -n Counter -f net10.0` | `Counter/Library.fs` |

In `Counter.csproj` or `Counter.fsproj`, make sure the existing
`PropertyGroup` contains `<Nullable>enable</Nullable>`. Add it if the template
omitted it. The [proof examples](../proofs.md) assume nullable checking
is enabled in both languages.

For VS Code, open the new `Counter` folder with the
[DotNetProve extension](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove).
The extension includes Z3 and enables contracts in its proof build.

## Follow along in a terminal

Install the [.NET tool](../cli.md#install-as-a-net-tool) once.

```sh
dotnet tool install -g DotNetProve
```

Add this line inside the same `PropertyGroup` so the compiler keeps
contract calls in the assembly.

```xml
<DefineConstants>$(DefineConstants);CONTRACTS_FULL</DefineConstants>
```

After each edit, run both commands in the `Counter` directory.

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Counter.dll
```

You can also [run from source](../cli.md#run-from-source) with the full
path to the compiled DLL.

[Start with the failing counter →](find-the-overflow.md)
