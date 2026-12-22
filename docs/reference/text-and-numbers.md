# Strings, floating point and decimal

Use this page to look up which string, `float`, `double`, `Half` and `decimal`
operations the prover can check, and how exact its answers are.

Two terms come up often. A check is **skipped** when it uses something the prover
doesn't support, so your question stays open. A **false failure** is a report of a
problem that real code can't have. Where an entry says "false failures only", the
prover knows less than .NET does. A correct rule may then fail, but a wrong rule is
never proved because of it.

## Strings

A string is a value that never changes. These work:

| Group | Supported |
| --- | --- |
| Where strings come from | Inputs, fields, literals, `string.Empty` |
| Reading | `Length`, the indexer, F#'s `String.length`, `string.IsNullOrEmpty` |
| Comparing | `==`, `!=` and `Equals`. They are ordinal, as in .NET. |
| Searching | `IndexOf(char)` and `IndexOf(char, int)` |
| Building | `Substring`, and `Concat`, which is `+` of two to four strings |

Other members of `String` are skipped. That includes `StartsWith`, other overloads
of `IndexOf`, `Format` and interpolation.

For example, this spec from [Strings.cs](../../tests/csharp/Strings.cs) is proved:

```csharp
[Prove] static bool ConcatLen(string a, string b) { Prove.Assume(a.Length < 1000 && b.Length < 1000); return (a + b).Length == a.Length + b.Length; }
```

The assumption is there because `a + b` could otherwise be longer than .NET allows.
See [literals and length limits](#literals-and-length-limits).

### Searching for a character

- The result is the index of the first matching UTF-16 code unit at or after the
  start, or −1 if there is none.
- A start equal to the length is valid. A negative start, or one beyond the end,
  throws.
- A search inside a quantified predicate is skipped. A quantified predicate is the
  condition you pass to `Contract.ForAll` or `Contract.Exists`.

### Arrays and lists of strings

- Fresh `string[]` arrays support length, reads and writes.
- A list or array stores string references in the same way as a string field does,
  including nulls and duplicates.
- For array inputs, and for arrays returned from calls with a contract, the prover
  tracks only the length and whether the array is null. It skips reading elements
  through those references, comparing the arrays by identity and converting them to
  other array types.
- `Contract.ForAll` and `Contract.Exists` can read elements of fresh string arrays
  and local string lists at the index they range over. They can test for null,
  compare text, and read lengths and characters.
- Comparing two whole stored strings at such an index checks length and contents.
  This can require a nested quantifier over the bytes of each pair.
- A substring or concatenation of variable length keeps its characters when it is
  stored in one of these collections.

See the [string sequence tests](../../tests/csharp/StringSequences.cs), and
[lists of strings](collections.md#lists-of-strings) for the supported list methods.

### Comparing text

- **A known length of at most 64.** If either string has one, as a short literal
  does, the two are compared character by character.
- **Whole strings of any length.** These are inputs, fields, literals, results of
  calls with a contract, and built strings that have been stored. Two of them are
  equal exactly when their texts are. The prover knows that:
  - Equal strings have the same length and characters.
  - Equality works in both directions, and carries over: if `a == b` and `b == c`,
    then `a == c`.
  - Unequal strings differ somewhere.
- **Built strings that were never stored.** Two strings made by `+` or `Substring`
  are compared only by length. A spec that needs to know more about them fails and
  isn't proved.

### Substrings and concatenation

`Substring` and `Concat` give a new string, with two exceptions that match .NET.
When the code shows that the result is the whole string, as in `s.Substring(0)`, it
is `s` itself. When the code shows that the result is empty, it is `""`.

Limits for strings built by `+` or `Substring`:

- `s.Substring(k)`, where `k` happens to be 0 at run time, is a new string here,
  though .NET returns `s` (false failures only).
- Stored in a field, a built string keeps its length. It keeps its text only when its
  length is a known constant of at most 64. A string made of literals qualifies, and
  `s + "!"` does not.
- When two branches join, a built string can meet a string that lives in other
  memory, as in `c ? a + b : "x"`. The result can't be used after that point, so the
  check is skipped.
- When it meets another built string of the same memory, the result counts as a new
  string once it is stored. It is neither of the two.
- Inside a quantified predicate, a branch that picks one of two strings, as in
  `i == 0 ? s : t`, is skipped.

### Literals and length limits

- Two literals with the same text are one string, and `""` is `string.Empty`. CoreCLR
  and NativeAOT both share literals this way, though the ECMA standard doesn't promise
  it (`CompilationRelaxations.NoStringInterning`).
- When a literal longer than 256 characters is compared with, or joined to, a string
  of unknown length, only its first 256 characters are known. The rest could be
  anything (false failures only).
- A string is at most as long as .NET's longest, 0x3FFFFFDF characters. A `+` that may
  go past that fails with `makes a string longer than .NET allows`, in the same way as
  `new T[n]` fails when `n` is too big. Limit the lengths with a `Requires` or
  `Prove.Assume`.

## Floating point and decimal

`float`, `double` and `System.Half` inputs cover every value: subnormals (the tiny
values next to zero), both signs of zero, infinities and `NaN`. Arithmetic and
comparisons use the IEEE floating-point operations of Z3, the solver behind the
prover.

```csharp
[Prove]
static bool Ordered(float x, float y)
    => (x < y || x >= y) == !(float.IsNaN(x) || float.IsNaN(y));

[ProveFails("returns false")]
static bool FloatRounding(float x)
{
    Prove.Assume(x == 16777216f);
    return x + 1 > x;
}
```

`Ordered` is proved. Any two values are ordered, except when one of them is `NaN`.
`FloatRounding` fails, as `[ProveFails]` says it should: at 16777216 a `float` has no
room for the extra 1, so `x + 1` rounds back to `x`.

- `Half` arithmetic runs in `float` and rounds back to `Half`.
- Division by zero can produce infinity or `NaN`.
- You can use `IsFinite`, `IsInfinity` and `IsNaN` in assumptions and contracts.
- Arithmetic can produce a quiet NaN with any sign and payload (the spare bits inside a
  `NaN`). A rule that depends on those bits can fail.

### Decimal

`decimal` uses a 96-bit coefficient and a scale from 0 to 28. The prover checks `+`,
`-`, `*`, `/`, `%`, comparisons, integer conversions and rounding to even. Overflow and
division by zero fail a proof. Values such as `1m` and `1.00m` compare equal.

### What is skipped

- Operations that inspect how a decimal is stored, including `GetBits` and `Scale`
- Conversions between decimal and binary floating point
- Unchecked floating-point casts to integers smaller than 32 bits

See the [C#](../../tests/csharp/Numbers.cs) and [F#](../../tests/fsharp/Numbers.fs)
specs for more examples.
