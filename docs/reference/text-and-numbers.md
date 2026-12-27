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
| Ordering | `string.CompareOrdinal`, and F#'s `compare`, `<`, `<=`, `>` and `>=` |
| Searching | `IndexOf(char)`, `IndexOf(char, int)`, `LastIndexOf(char)`, `LastIndexOf(char, int)`, `Contains`, `StartsWith` and `EndsWith` |
| Blank text and digits | `string.IsNullOrWhiteSpace`, `char.IsWhiteSpace` and `char.IsDigit` |
| Unicode | `char.GetUnicodeCategory(char)` and F# predicates over `string.EnumerateRunes()` |
| Building | `ToCharArray()`, `new string(char[])` and `new string(char[], start, length)` on managed .NET, `Substring`, `Trim`, `TrimStart`, `TrimEnd`, and `Concat` with two to four strings or a fresh string array of known length up to 64 |

Other members of `String` are skipped. That includes other overloads of `IndexOf` and `LastIndexOf`,
`Split`, `Replace`, `ToLowerInvariant` and `Format`. For F# interpolation,
see [validation messages](#f-interpolated-validation-messages).

For example, this spec from [Strings.cs](../../tests/csharp/Strings.cs) is proved:

```csharp
[Prove] static bool ConcatLen(string a, string b) { Prove.Assume(a.Length < 1000 && b.Length < 1000); return (a + b).Length == a.Length + b.Length; }
```

The assumption is there because `a + b` could otherwise be longer than .NET allows.
See [literals and length limits](#literals-and-length-limits).

### Unicode categories and runes

`Char.GetUnicodeCategory` classifies one UTF-16 code unit using the Unicode
table of the runtime running the prover. A surrogate has category
`Surrogate`, even when it belongs to a pair.

For a whole Unicode scalar, pass `s.EnumerateRunes()` to `Seq.exists` or
`Seq.forall` and read `r.Value` in the callback. For example, the
[runePair check](../../tests/validation-fsharp/Specs.fs) sees one value
`0x1F600` for the two code units of 😀. An unpaired surrogate produces
`0xFFFD`. Calling the method on a null string throws. A `Rune` argument, field
or array item can be any Unicode scalar, so `r.Value` is at most `0x10FFFF` and
never a surrogate. Other uses of the
enumerator, including manual iteration, are outside this model.

### F# interpolated validation messages

In the [interpolation examples](../../tests/functions-fsharp/Interpolation.fs),
`within` returns `Error $"must be at most {limit} characters."` for long text.
With a limit of 128, `intHole` proves that an error means there are at least
129 characters. Each expression in braces still runs. For example,
`unsafeHole` fails when the divisor is zero.

- Plain holes can contain strings, Booleans, signed and unsigned integers
  through 64 bits, `single`, `double` and `decimal`. Boolean text is exactly
  `True` or `False`.
- A generic hole can use the concrete type supplied at the call. For example,
  `label "count" 0` formats `field` as a string in `$"{field} must be positive."`.
  If the formatter is unknown, give the parameter a supported type annotation
  such as `(field: string)` when that matches the API.
- Numeric characters are unknown. The prover counts decimal digits for integers
  and includes the minus sign for invariant formatting such as `{string limit}`.
  For floating point and decimal values it uses length bounds. A check of
  the actual digits can give a false failure.
- When the compiler uses the current culture, a negative sign, a decimal
  separator or a special floating-point value can have custom text. The prover
  checks the size of each formatted number before checking the whole message.
  For example, a 32,767-character minus sign and one digit exceed the 16-bit
  string limit. Conservative bounds can produce false failures. Invariant
  formatting avoids that uncertainty when it matches the intended behavior.
- Conditional holes evaluate the selected branch, including any exceptions.
  When the compiler uses `String.Concat(string[])`, the prover supports fresh
  arrays of known length up to 64 components, including the literal pieces.
- Explicit formats, alignment and user-defined formatters are outside this
  model. A skipped check leaves the claim open.

### Searching for a character

- `IndexOf` searches forward from the start index, including that index.
  The default start is zero. A start equal to the length is valid.
- `LastIndexOf` searches backward from the start index, including that
  index. The default start is the last character. On an empty string
  it returns −1 for any starting index.
- Both searches compare UTF-16 code units and return −1 on a miss.
  On nonempty strings an invalid start throws `ArgumentOutOfRangeException`.
  For `IndexOf` on an empty string only zero is valid.
- A search inside a quantified predicate is skipped. A quantified predicate is the
  condition you pass to `Contract.ForAll` or `Contract.Exists`.

### Prefixes, suffixes and contained text

`StartsWith(string)` and `EndsWith(string)` follow the culture of the computer they
run on, so the same call can give different answers. The prover skips them and says
so. Pass `StringComparison.Ordinal` to compare characters exactly:

```csharp
[Prove]
static bool SecureLink(string url)
{
    Prove.Assume(url != null && url.StartsWith("https:", StringComparison.Ordinal));
    return url.Length >= 6 && url[0] == 'h' && url.Contains(':');
}
```

- The overloads that take a `char` are always ordinal. So is `Contains(string)`.
- Every other `StringComparison` is skipped, including `OrdinalIgnoreCase`.
- The text you pass to `Contains` must be a literal, or another string whose length
  is a known constant of at most 64. `StartsWith` and `EndsWith` accept any string.

### Blank text and trimming

`IsNullOrWhiteSpace`, `IsWhiteSpace` and `Trim` use .NET's full list of whitespace
characters, which has 25 entries. `IsDigit` accepts the decimal digits of every
script, so it accepts more than `0` to `9`:

```csharp
[ProveFails("returns false")]
static bool OnlyAsciiDigits(char c) => char.IsDigit(c) == (c >= '0' && c <= '9');
```

The report gives a digit from another script:

```text
OnlyAsciiDigits (nint 64): fails, as it must: returns false at FrameworkText::OnlyAsciiDigits when c = 7232 (0x1C40)
```

`Trim`, `TrimStart` and `TrimEnd` work without an argument or with one `char`. After
`Trim()` the prover knows that:

- The text neither starts nor ends with whitespace.
- It is empty exactly when the original was blank.
- Trimming it again changes nothing.

`Trim` with several characters is skipped, and so is `Trim` inside a quantified
predicate. A trimmed string counts as a [built string](#comparing-text) when you
compare or store it.

A [`StateMachine`](../business-rules.md) proof skips `IsNullOrWhiteSpace`, because it
looks at every character of a text of unknown length. Move that test into an
[opaque helper](fsharp.md#opaque-deterministic-helpers) of your own if the rule
doesn't depend on what counts as blank.

### Ordering text

`string.CompareOrdinal` orders text by its UTF-16 code units, and null comes first.
F#'s `compare`, `<` and the other operators use the same order for strings.

At the first difference, the result is the difference between the two characters.
When one text starts with the other, .NET versions return different numbers, so the
prover knows only the sign. Test `CompareOrdinal(a, b) < 0`, and don't compare it
with `-1`. A call inside a quantified predicate is skipped.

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
- **Built strings that were never stored.** Two strings made by `+`, `Substring` or `new string(char[])`
  are compared only by length. A spec that needs to know more about them fails and
  isn't proved.

### Copying a character array

The managed [character array constructor](https://learn.microsoft.com/en-us/dotnet/api/system.string.-ctor?view=net-10.0)
copies the current UTF-16 code units, including embedded zeroes. Later writes
through an alias of the array leave the string unchanged. A nonempty copy
allocates and its length must fit the [string length limit](#literals-and-length-limits).

- `new string(chars)` treats a null or empty array as empty text.
  [Merge Strings Alternately](../leetcode/merge-strings-alternately.md)
  checks each character after construction.
- `new string(chars, start, length)` requires a non-null array even when
  `length` is zero. A null array throws `ArgumentNullException`. A negative
  index, negative length or range outside the array throws
  `ArgumentOutOfRangeException`. An empty slice at the end is valid.
- `text.ToCharArray()` copies the text into writable storage. For example,
  `"abcd".Substring(1, 2).ToCharArray()` contains `b` and `c`. Writing to
  the array leaves the original text unchanged. An empty result can be
  shared. The overload taking a start index and length is outside this rule.

See [Reverse Vowels](../leetcode/reverse-vowels-of-a-string.md) for a
round trip through a writable copy and the
[regression tests](../../tests/csharp/Strings.cs) for boundary cases.

### Substrings and concatenation

`Substring` and `Concat` give a new string, with two exceptions that match .NET.
When the code shows that the result is the whole string, as in `s.Substring(0)`, it
is `s` itself. When the code shows that the result is empty, it is `""`.

The following limits also apply to strings built from character arrays, where relevant.

- `s.Substring(k)`, where `k` happens to be 0 at run time, is a new string here,
  though .NET returns `s` (false failures only).
- Stored in a field, a built string keeps its length. It keeps its text only when its
  length is a known constant of at most 64. A string made of literals qualifies, and
  `s + "!"` does not.
- A branch can choose between strings in different immutable regions, as in
  `c ? s.Substring(0, n) : ""`. Length and character reads follow the selected
  branch, including the start offset of each substring. See
  [Greatest Common Divisor of Strings](../leetcode/greatest-common-divisor-of-strings.md).
- When two computed strings meet without a shared identity, the result counts
  as a new string once stored. Use the length and characters to specify the text.
- Inside a quantified predicate, a branch that picks one of two strings, as in
  `i == 0 ? s : t`, is skipped.

### Nested repetitions

`EncodedText` accepts a nonempty string of lowercase ASCII letters and
`k[body]` terms, with nesting and concatenation. A count is a positive
decimal integer. `DecodedText` compares the entire result with the text
obtained by replacing each term with that many copies of its decoded body.

```csharp
[Prove, NoThrow, NoOverflow]
static bool FullExpansion(string text)
{
    Prove.Assume(Prove.EncodedText(text, 30, 300, 100000));
    return Prove.DecodedText(text, new Solution().DecodeString(text));
}
```

Supply positive literal limits for the encoded length, repeat count and
decoded length. The checker supports limits up to 100,000, 10,000 and
100,000 respectively. It follows an indexed character scan, a stack of
string and count pairs, and a fresh character buffer at each close.
The supported copy uses `AsSpan`, `CopyTo` and the next unused offset.
See [Decode String](../leetcode/proof-steps.md#decode-string).

### Two-party turns

`TwoPartySeats` requires a nonempty string of `R` and `D` with a positive
literal length limit up to 10,000. A senator bans one opponent, then
returns after the other live turns. Play stops when one party remains.
`OptimalParty` compares the result with the winning party under optimal play,
spelled `Radiant` or `Dire`.

```csharp
[Prove, NoThrow, NoOverflow]
static bool WinningParty(string seats)
{
    Prove.Assume(Prove.TwoPartySeats(seats, 10000));
    return Prove.OptimalParty(seats, new Solution().PredictPartyVictory(seats));
}
```

The checker follows the indexed partition into two integer queues, the
first opposing turns, the next-round calculation and the winning label.
See [Dota2 Senate](../leetcode/proof-steps.md#dota2-senate) for the
comparison of greedy and alternative bans.

Both checks require optimized C# or F# code and a direct call on a fresh
stateless receiver. The induction rules use standard library semantics for
strings, spans, stacks and queues and assume sufficient memory. The input
markers describe legal inputs. They make no claim about malformed inputs.
Changes outside the supported compiled forms can give a skip, leaving the
public behavior unresolved.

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
- When comparing two `double` quotients of converted `int` values,
  a shared nonzero divisor makes equality equivalent to equality of
  the numerators. The prover also handles zero divisors and unequal divisors. See [comparing averages](../leetcode/prover-gaps.md#comparing-averages).
- You can use `IsFinite`, `IsInfinity` and `IsNaN` in assumptions and contracts.
- Arithmetic can produce a quiet NaN with any sign and payload (the spare bits inside a
  `NaN`). A rule that depends on those bits can fail.

### Comparing scaled ratios

For signed integer inputs converted to `double`, the prover can compare
`(n / d) * k <= t` with `n / d <= t / k`, where every division is floating
point and `k` is a positive integer constant up to 1024. With a positive
denominator both tests are monotone in the numerator. Rounding can still
make them disagree. At `n = 55`, `d = 100`, `k = 100` and `t = 55`, the first
test fails because the product rounds to `55.00000000000001`.

For each integer threshold from zero through `k`, the prover checks both
rounded comparisons at the last integer numerator predicted by exact
arithmetic and the next integer. It checks positive denominators through
`floor(1048576 / k)`. It uses agreement only within these bounds and only
for thresholds that pass every boundary check. Other cases still go to
the ordinary floating-point solver. The [F# tests](../../tests/fsharp/ScanAndRatio.fs)
cover disagreements, zero and negative divisors, and two different scales.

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
