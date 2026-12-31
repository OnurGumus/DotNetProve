# C# contracts on a method and its caller

Reuse existing markers. For a new setup, prefer
[`DotNetProve.Annotations`](../SKILL.md#set-up-proof-attributes) with
`PrivateAssets="all"`. The package includes `Prove.cs` automatically.

For a local file instead, run `dotnet prove annotations csharp` or include
`annotations/Prove.cs` once from the matching checkout.
For CLI 0.1.32 use [Prove.cs from that release](https://github.com/OnurGumus/DotNetProve/blob/v0.1.32/annotations/Prove.cs).

Append `CONTRACTS_FULL` only in the proof build, as shown in the
[contract setup](https://onurgumus.github.io/DotNetProve/how-to/specs.html#set-up-contracts).

Suppose the API accepts nonnegative totals in cents and gives a 20% discount
rounded down. For discount `d`, the total must lie between `5d` inclusive and
`5(d + 1)` exclusive. Widen before doing arithmetic in the contract.
The calculation must leave existing state alone, never throw on valid
inputs and avoid intermediate overflow.

```csharp
using System.Diagnostics.Contracts;

public static class Pricing
{
    [Pure, NoThrow, NoOverflow]
    public static int Discount(int total)
    {
        Contract.Requires(total >= 0);
        Contract.Ensures(5L * Contract.Result<int>() <= total);
        Contract.Ensures(total < 5L * (Contract.Result<int>() + 1L));
        return total / 5;
    }

    public static int NetPrice(int total)
    {
        Contract.Requires(total >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= total);
        return total - Discount(total);
    }
}
```

Check `--only Discount` and `--only NetPrice`, then the full assembly.
The caller establishes the input requirement and uses the rounding
guarantees to prove its own bounds. Both methods are checked directly.

Try each fault separately to see which guarantee catches it.

- Returning `total / 4` breaks the rounding postcondition at four cents,
  even though the net price stays in range.
- Computing `total * 20 / 100` violates `NoOverflow` at `107374183` cents.
  The product overflows before division.
- Calling `Discount(total - 1)` breaks the precondition at zero.
  Fix the call and keep zero in the caller's domain.

## Check stack spans and vector lanes

For a constant-size `Span<T> buffer = stackalloc T[n]` on .NET, check both
the stored value and the bounds. The model handles fixed-width primitive
elements totaling 1 to 4096 bytes. It does not check available stack space.
For `Vector128.Create(a, b, c, d).GetElement(i)` with integer lanes, check
the reported model. A software path report leaves hardware acceleration
unchecked. On Zero, supply the matching `BflatLib.dll` with `--ref` for
byte and character span searches and two-string `Path.Combine`.

## Transfer a buffer or lend it for a call

In this API, `Prepare` takes ownership and returns the prepared buffer.
`Stamp` only needs temporary write access. `View` returns a shared reference
that depends on its input.

```csharp
public static class Buffers
{
    static void Stamp([BorrowedMut] byte[] data)
    {
        if (data.Length > 0) data[0] = 1;
    }

    [return: BorrowedFrom(nameof(data))]
    static byte[] View([Borrowed] byte[] data) => data;

    [return: Owned]
    static byte[] Prepare([Owned] byte[] data)
    {
        Stamp(data);
        return data;
    }

    [CheckOwnership]
    public static byte ReadHeader()
    {
        var original = new byte[1];
        var ready = Prepare(original);
        var view = View(ready);
        return view[0];
    }
}
```

Check all four methods. Try each change separately in `ReadHeader`.

- Use `View(original)` after the transfer. Only `ready` owns the buffer now.
- Insert `Stamp(ready);` just before the return. The mutable borrow
  invalidates the earlier view. Take a new view after the edit.
