# DotNetProve

`dotnet prove` asks the [Z3](https://github.com/Z3Prover/z3) theorem prover whether a property of your
C# or F# code holds for **every** input, not a sample of them. When it doesn't, it names an input that
breaks it.

```text
ok   DiscountNeverExceedsTotal (nint 64): proved (with the contracts of Pricing::Discount)
ok   NegativeTotal (nint 64): fails, as it must: breaks the Requires of Pricing::Discount
     at Pricing::NegativeTotal IL_0007 when total = -2147483648 (0x80000000)
```

## Why

Unit tests and property tests try some inputs. Overflow guards, bit tricks and off-by-one bounds fail on
one input in billions, and a business rule like "a discount never exceeds the total" has to hold for
all of them. A prover checks every one.

The second reason is **contracts that move along calls**. A method states what it needs
(`Contract.Requires`) and what it promises (`Contract.Ensures`). Each method is proved on its own, and
each call is checked against what the callee needs. So "the index must be 3..5" travels up the call
chain to the code that reads the input, the way the old Code Contracts static checker worked.

## How it works

It reads the compiled IL (so C# and F# alike), runs your spec on symbolic inputs, inlines the methods
it calls (yours and the runtime's `System.Private.CoreLib`), and turns each path into bit-vector
formulas for Z3. Integers are exact: overflow, `MinValue / -1` and shifts are modelled as .NET runs them.

## Use

Needs the .NET 10 SDK or newer and a `z3` binary (`pip install z3-solver`, `brew install z3`, or
`apt install z3`).

```sh
dotnet run -c Release --project src/DotNetProve -- path/to/bin/Release/net10.0/MySpecs.dll
```

(No NuGet package yet: `dotnet tool install -g DotNetProve` comes with the first release.)

### Write a spec

Copy [`annotations/Prove.cs`](annotations/Prove.cs) into the project. Define `CONTRACTS_FULL`, or
`Contract.Requires`/`Ensures` compile to nothing (they are `[Conditional("CONTRACTS_FULL")]`, so normal
builds pay nothing for them):

```xml
<DefineConstants>$(DefineConstants);CONTRACTS_FULL</DefineConstants>
```

```csharp
public sealed record Order(int Total, Tier Tier);

public static int Discount(Order o)
{
    Contract.Requires(o is not null && o.Total >= 0);
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= o.Total);
    return o.Tier switch { Tier.Gold => o.Total / 5, Tier.Silver => o.Total / 10, _ => 0 };
}

[Prove]
static bool DiscountNeverExceedsTotal(int total, Tier t)
{
    Prove.Assume(total >= 0);                       // a precondition of the spec
    return Discount(new Order(total, t)) <= total;
}
```

Every method with a contract is proved too. `[ProveFails]` marks a spec that must fail, which checks the
checker. F#: see [`tests/fsharp`](tests/fsharp). `Prove` must be in the global namespace, and
`Prove.Assume` must be `NoInlining`, because fsc inlines an empty method and the call is the mark.

### Options

```text
dotnet prove <specs.dll> [--ref a.dll] [--corelib p.dll] [--no-neighbours] [--z3 path]
                         [--only name] [--widths 32,64] [--timeout s]
```

By default it reads every assembly beside the specs that has IL, plus the CoreLib of the runtime the
tool runs on. Exit code 0 if every spec holds, 1 if any fails or is skipped.

## What it covers

Integers, bools, chars, enums, spans and arrays of numbers, structs and classes (records too) whose
fields hold those or other objects, null, contracts, closed class hierarchies, and loops with a bound.

It **skips** a spec that reaches floats, strings, collections such as `List<T>`, generic types other
than `Span<T>`, `stackalloc`, a virtual call on an open hierarchy, or a static constructor. CoreLib's
throw paths hit that last one through `System.SR`, which is why `Math.Abs` is skipped for now. A
skipped spec counts as a failure and is reported with what stopped it.

Hardware intrinsics: `IsSupported` is taken as false, so what is proved is CoreLib's software path,
not the AVX/NEON one your machine runs.

## Origin

The engine started as `scripts/prove` in [zero-csharp](https://github.com/OnurGumus/zero-csharp), which
proves its own core library with it, at the state of zero-csharp PR #538. It is developed here from now on.

## Tests

```sh
tests/run.sh            # builds tests/csharp and tests/fsharp, compares with tests/*.expected
tests/run.sh --update   # after an intended change of the report
```

Counterexamples depend on the Z3 version; CI pins `z3-solver==5.5.0.0`.

## Licence

MIT
