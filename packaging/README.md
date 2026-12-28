# DotNetProve build packages

Add the references you need to an SDK-style C# or F# project using the .NET 10 SDK.

```xml
<ItemGroup>
  <PackageReference Include="DotNetProve.Annotations" Version="@VERSION@" PrivateAssets="all" />
  <PackageReference Include="DotNetProve.MSBuild" Version="@VERSION@" PrivateAssets="all" />
</ItemGroup>
```

**DotNetProve.Annotations** compiles the matching source file into your project.
Remove an existing local copy of Prove.cs or Prove.fs first. F# annotations
compile before your source files. There is no annotation assembly.

**DotNetProve.MSBuild** runs only with `dotnet build -p:Prove=true` or
`<Prove>true</Prove>`. It installs DotNetProve @VERSION@ in the intermediate
directory on first use. Set `DotNetProveNuGetConfig` to a NuGet.config path
to select sources for the tool. The separate proof build defines
`CONTRACTS_FULL` and sets `ProofBuild=true`. Proof failures appear as build
errors. The ordinary output keeps its original compilation settings.
Use `DotNetProveArguments` for simple space-separated options such as
`--no-neighbours`. Disabling automatic reference discovery may leave checks
unresolved.

[Writing a spec](https://onurgumus.github.io/DotNetProve/how-to/specs.html)
