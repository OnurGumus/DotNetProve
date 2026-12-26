# Tutorial

A unit test runs your code on the inputs you picked. A proof checks it for
**every** input your code allows, and when one breaks it, DotNetProve shows you
that input. Here you'll check a one-line counter: can adding one to a number
ever make it smaller?

1. [Find the overflow](find-the-overflow.md). State what the method promises and
   let DotNetProve find the input that breaks the promise.
2. [Fix the counter](fix-the-counter.md). Change the code so the promise holds,
   then make the promise exact.
3. [Check it with a spec](write-a-spec.md). Write a separate check, like a test
   that covers every input, about two calls to the counter.

It takes about 15 minutes, in C# or F#.

## Set up a scratch project

With the [tools installed](../get-started/index.md#install), run **one** of these commands in an empty directory.

| Language | Command | File to replace |
| --- | --- | --- |
| C# | `dotnet new classlib -n Counter -f net10.0` | `Counter/Class1.cs` |
| F# | `dotnet new classlib -lang F# -n Counter -f net10.0` | `Counter/Library.fs` |

Open `Counter.csproj` or `Counter.fsproj` and put these two lines inside its
existing `PropertyGroup`. If the template already has a `Nullable` line, keep
just one.

```xml
<Nullable>enable</Nullable>
<DefineConstants Condition="'$(Configuration)' == 'Release'">$(DefineConstants);CONTRACTS_FULL</DefineConstants>
```

- **`Nullable`** turns on nullable checking. A type written without `?` then
  can't be null, and DotNetProve relies on that. Without it, any object could be
  null, and a proof would have to rule that out at every use.
- **`CONTRACTS_FULL`** keeps the `Contract.Requires` and `Contract.Ensures`
  calls you'll write in the compiled program. Without it, the compiler leaves them
  out and there is nothing to check. The `Condition` sets it only in the Release
  build, the one DotNetProve reads: a program built with it stops at its first
  contract call when it runs, so your Debug build and tests stay without it. The
  VS Code extension makes its own build with it, so it only needs `Nullable`.

## Check in VS Code or in a terminal

<a id="follow-along-in-a-terminal"></a>

- **VS Code.** Open the `Counter` folder. The extension checks as you edit
  and marks the contract line that fails.
- **Terminal.** Run these commands in the `Counter` directory after each edit.
  Build first so the DLL contains your latest change.

  ```sh
  dotnet build -c Release
  dotnet prove bin/Release/net10.0/Counter.dll
  ```

[Start with the failing counter →](find-the-overflow.md)
