# Developing DotNetProve

## Tests

Use the .NET 10 SDK or newer and [install Z3](docs/cli.md#run-from-source).
The test script accepts a `z3` executable on PATH or a path in `Z3`.

```sh
tests/run.sh            # build and compare the reports for tests and examples
tests/run.sh --update   # after an intended change to the reports
```

Counterexamples depend on the Z3 version. CI pins `z3-solver==5.5.0.0`.

## Releasing

Set `<Version>` in `src/DotNetProve/DotNetProve.csproj`, then push a tag `v<version>`. The release
workflow runs the tests, packs every package and pushes it to nuget.org through trusted publishing.
The nuget.org policy names this repository and `release.yml`, so no API key is stored.

## Origin

The engine began as `scripts/prove` in [zero-csharp](https://github.com/OnurGumus/zero-csharp),
which uses it to prove its core library. Development moved here after zero-csharp PR #538.
