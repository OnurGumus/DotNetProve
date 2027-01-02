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
| Searching | `IndexOfAny(char[])`, `IndexOf(char)`, `IndexOf(char, int)`, `LastIndexOf(char)`, `LastIndexOf(char, int)`, `Contains`, `StartsWith` and `EndsWith` |
| Case conversion | [`ToUpperInvariant()` and `ToLowerInvariant()`](#invariant-casing) on managed .NET |
| Blank text and digits | `string.IsNullOrWhiteSpace`, `char.IsWhiteSpace`, `char.IsDigit` and `char.IsAsciiDigit` |
| Unicode | `Char.GetUnicodeCategory`, `Rune.GetUnicodeCategory`, `XmlConvert.IsXmlChar`, `XmlConvert.IsXmlSurrogatePair` and F# predicates over `string.EnumerateRunes()` |
| Splitting | [`Split(char)` with `StringSplitOptions.None`](#splitting-on-one-character) on managed .NET |
| Building | `char.ToString(c)`, [repeated text](#repeating-text), `ToCharArray()`, `new string(char[])` and `new string(char[], start, length)` on managed .NET, [`Remove(start, count)`](#removing-a-range), `Substring`, `Trim`, `TrimStart`, `TrimEnd`, and `Concat` with two to four strings or a fresh string array of known length up to 64 |

Other members of `String` are skipped. That includes other overloads of `IndexOf`, `LastIndexOf` and
`Split`, as well as `Replace`, `ToLower`, `ToUpper` and `Format`. For C# interpolation
and `ToString`, see [numbers as text](#numbers-as-text). For F# interpolation,
see [validation messages](#f-interpolated-validation-messages).

For example, this spec from [Strings.cs](../../tests/csharp/Strings.cs) is proved:

```csharp
[Prove] static bool ConcatLen(string a, string b) { Prove.Assume(a.Length < 1000 && b.Length < 1000); return (a + b).Length == a.Length + b.Length; }
```

The assumption is there because `a + b` could otherwise be longer than .NET allows.
See [literals and length limits](#literals-and-length-limits).

### Invariant casing

On managed .NET, `text.ToUpperInvariant()` and `text.ToLowerInvariant()`
return non-null strings with the same UTF-16 length as `text`. A null
receiver throws `NullReferenceException`. Equal input text gives equal
results for the same method, even when the inputs are distinct objects.

The prover evaluates literal inputs on its runtime. For example,
`"abc".ToUpperInvariant()` gives `"ABC"`. For symbolic inputs the
characters are unknown. The [F# check `sameCase`](../../tests/text-results-fsharp/Specs.fs)
compares the two methods and fails for `"a"`. The prover checks potential
failures against concrete examples, including strings of the length
suggested by the solver. For example, [`upperPart`](../../tests/validation-mutations/Specs.fs)
promises at most 50 characters. Changing the limit to 51 breaks that promise
on 51 copies of `A`. An unconfirmed failure remains inconclusive. Reference
identity of the result is unsupported.

### URI escaping, regex replacement and JSON names

[The F# checks](../../tests/text-results-fsharp/Specs.fs) illustrate what you can
conclude from these managed .NET calls.

- `Uri.EscapeDataString(string)` returns a non-null string. Its length is
  between the input length and nine times that length in UTF-16 units.
  A three-byte UTF-8 character like `漢` expands to nine characters.
  The output uses ASCII letters, digits and `-._~%`. Null throws
  `ArgumentNullException`. If the upper bound might exceed string capacity,
  the result depends on the output fitting. The report lists this as `uri`.
- `Uri.UnescapeDataString(string)` returns non-null text no longer than the
  input in UTF-16 units. Equal inputs give equal results. Literal inputs
  are decoded directly. Null throws `ArgumentNullException`.
  Unescaping the complete result of `Uri.EscapeDataString(s)` recovers
  `s` when its UTF-16 is well formed. Each lone surrogate becomes U+FFFD.
- For `Regex.Replace(input, pattern, replacement)`, supply literal pattern
  and replacement strings. The verifier parses the pattern and checks for
  null arguments. For literal input it can compute the replacement exactly
  when the pattern is case-sensitive or uses `RegexOptions.CultureInvariant`.
  The verifier allows 25 ms per match, up to 256 UTF-16 units each for
  input, pattern and output, and 64 for the replacement. A timeout,
  culture dependence or a larger example leaves the text symbolic.
  A proof lists any remaining assumptions under `regex`, including the
  program's configured match timeout. A case-sensitive pattern
  needs no culture assumption. Deleting a match, keeping the whole match
  or using a single existing digit capture in a simple pattern cannot
  increase the length. For example, replacing `([0-9])[0-9]+` with `$1`
  leaves only the timeout assumption. To remove it, pass `RegexOptions.None`
  and `Regex.InfiniteMatchTimeout` as the last two arguments. A malformed
  pattern can throw `RegexParseException`. Computed patterns and replacements
  are unsupported.
- `JsonNamingPolicy.CamelCase.ConvertName(name)` preserves null and length.
  The rule applies only to the policy returned by the framework getter.
  It does not cover arbitrary policy overrides.

Equal input text gives equal output text for the same operation and options.
The verifier evaluates literal URI and camel-case inputs directly. For
other inputs it checks possible failures against concrete examples or paths
that avoid the modeled calls. A failed search leaves the check inconclusive.
For URI escaping, the verifier tries empty and single-character inputs as
well as short inputs of the length suggested by the solver. It can also
construct an example for a proposed escaped length by combining `漢`, `/`
and `a`. This search tries up to 1,024 escaped characters per call and
4,096 across calls. It checks the actual .NET output before reporting a
counterexample.

For a possible counterexample involving `Regex.Replace`, the verifier can run
the literal pattern on short sample strings with a finite match timeout. If
`DateTimeOffset.TryParseExact` reads the result, it also checks the parse,
UTC ticks and offset using the supplied invariant formats. Of the 48 regex
samples across calls, at most 16 go to second dates for detecting swapped
timestamps. This leaves room for the first date and invalid inputs on later
calls. A sample can confirm a counterexample or an allowed input. Missing
a sample cannot establish that a claim holds for every input.
Reference identity of transformed text is unsupported.

### UTF-16 little-endian encoding

For a non-null string `s`, `Encoding.Unicode.GetBytes(s)` returns exactly
`2 * s.Length` bytes. `Encoding.Unicode.GetByteCount(s)` gives the same
count. Neither includes a byte order mark. Both throw
`ArgumentNullException` for a null string.

To get the byte order mark separately, read `Preamble` or call
`GetPreamble()`. The shared `Encoding.Unicode` instance gives `FF FE`
and `Encoding.UTF8` gives `EF BB BF`. The property exposes a read-only
span. Each call to the method returns a fresh array.

The prover also checks `GetByteCount` and `GetBytes` on a `char[]`, including
an index and count. `GetByteCount` accepts a `ReadOnlySpan<char>` too.
For UTF-16, a count above 1,073,741,823 code units would overflow the
signed byte count and throws `ArgumentOutOfRangeException`. Creating the
output array also requires the byte count to fit in an array.

The prover checks each code unit's low byte followed by its high byte.
A valid surrogate pair keeps all four bytes. A lone surrogate becomes
U+FFFD (`FD FF`), including when a substring splits a pair. See the
[F# checks for individual units, pairs and substrings](../../tests/text-results-fsharp/Encoding.fs).

`Encoding.Unicode.GetCharCount(bytes)` counts UTF-16 code units. It rounds
half the byte count up because an unmatched trailing byte becomes U+FFFD.
`GetString(bytes)` reads the array as it was at the call. It replaces lone
surrogates and keeps a leading byte order mark as U+FEFF. Both methods
throw `ArgumentNullException` for a null array.

All four methods also accept an index and count. These are UTF-16 code
units for string or character input and bytes for byte arrays. A range can start at
the end if its count is zero. Negative indices, negative counts and
ranges beyond the end throw `ArgumentOutOfRangeException`. Null input
takes precedence over an invalid range.

The decoder starts a new code unit at the first selected byte, even at
an odd offset. A surrogate cannot pair with a unit outside the selected
range. `GetString` and `GetCharCount` also accept a `ReadOnlySpan<byte>`,
including an empty span.

On .NET 10, `Encoding.Unicode.GetBytes("")` creates a fresh array.
`Encoding.Unicode.GetBytes("abc", 1, 0)` returns `Array.Empty<byte>()`.
When an input array might be that same empty array, a reference
comparison can remain unresolved.

Counting can succeed even when the decoded string would exceed the .NET
length limit. For example, 2,147,483,583 bytes would produce 1,073,741,792
code units, one more than the limit. The prover reports this error at
`GetString`.

### UTF-8 and Base64Url

For non-null text of length `n`, `Encoding.UTF8.GetBytes(text)` returns
between `n` and `3L * n` bytes. A lone surrogate becomes the replacement
character. Null throws `ArgumentNullException`. The empty array can be
shared. If the upper bound might exceed array capacity, check the
`utf8` assumption in the report.

The verifier encodes short literals directly. For symbolic text it uses
the length bounds and gives equal input text the same bytes. A failure
that depends on those bounds needs a concrete example. If the verifier
cannot confirm one, the check remains inconclusive.

`Base64Url.EncodeToString(ReadOnlySpan<byte>)` reads the bytes in the
span at the call. It returns an unpadded string of length
`(4L * n + 2L) / 3L` for `n` bytes. The arithmetic uses 64 bits so it
cannot wrap for large spans. The result must fit in a .NET string.
The token contains only ASCII letters, digits, `-` and `_`. It passes
`Base64Url.IsValid`. Decoding the complete token with
`Base64Url.DecodeFromChars` copies the original bytes, even if the array
behind the span has changed since encoding.

The [F# examples](../../tests/text-results-fsharp/Encoding.fs) combine
the two operations. At most 100 UTF-16 code units give at most 300 bytes
and then at most 400 URL-safe characters. The `roundTrip` check starts
with up to three ASCII characters and verifies that encoding and decoding
them through both APIs recovers the original text. The same rule applies
to any well-formed UTF-16 input that fits the size limits. A surrogate
pair survives the round trip. Each lone surrogate becomes U+FFFD.
For a direct UTF-8 round trip, pass the unchanged byte array returned
by `GetBytes` to `GetString`.

For the reverse direction, guard `Base64Url.DecodeFromChars(text)` with
`Base64Url.IsValid(text)`. Both read a `ReadOnlySpan<char>`. The implicit
conversion from a null string gives an empty span. Equal characters give
the same validity result. An invalid token throws `FormatException` when
decoded. A valid token yields a byte array no longer than the span.

`Encoding.UTF8.GetString(byte[])` throws `ArgumentNullException` on null.
Otherwise the returned string has at most one UTF-16 unit per byte.
Check the `utf8` capacity assumption for large input arrays.

The [decoding checks](../../tests/validation-mutations/Specs.fs) include
the literal `"SGk"`, which decodes to `"Hi"`. For arbitrary symbolic input outside these pairs,
the model uses length bounds. It checks potential failures against short inputs
with the runtime decoder. If `DateTimeOffset.TryParseExact` reads that text,
the check also uses the actual parse result, UTC ticks and offset. A failure
it cannot confirm stays inconclusive. The samples do not limit preconditions
that only constrain the input length.

### Unicode categories and runes

`Char.GetUnicodeCategory` classifies one UTF-16 code unit using the Unicode
table of the runtime running the prover. A surrogate has category
`Surrogate`, even when it belongs to a pair.

Use `Rune.GetUnicodeCategory(r)` for a whole scalar, including values
above U+FFFF. [XML checks](../../tests/validation-fsharp/Inputs.fs)
can call `XmlConvert.IsXmlChar(c)` for one code unit or
`XmlConvert.IsXmlSurrogatePair(low, high)` with the low surrogate first.
These calls work inside sequence predicates. An unread library call can
leave a predicate unresolved even if it has no visible stores.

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
- Integer digits are exact. `exactDigit` proves that the fifth character of
  `$"car-{digit}"` is the digit itself. Invariant formatting such as
  `{string limit}` also has an exact minus sign. For floating point and decimal
  values the characters are unknown and the prover uses length bounds. A check
  of those characters can give a false failure.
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

### Numbers as text

On managed .NET, C# interpolation, `n.ToString()` and `"car-" + n` give the exact
decimal digits of any integer type up to 64 bits. These specs come from
[NumberText.cs](../../tests/csharp/NumberText.cs):

```csharp
[Prove] static bool Prefix(int n) => $"car-{n}".StartsWith("car-", StringComparison.Ordinal);
[ProveFails("n = 731")] static bool OneNumber(int n) => $"car-{n}" != "car-731";
[Prove] static bool CultureRoundTrip(int n) => int.Parse(n.ToString()) == n;
```

`OneNumber` fails because 731 gives exactly that text.

- Holes can contain integers, strings, Booleans and characters. A format such as
  `{n:x4}`, an alignment or another type is skipped.
- A negative number uses the minus sign of the current culture, which some
  cultures write differently. `$"<{n}>" == "<-12>"` therefore fails for -12. Pass
  `CultureInfo.InvariantCulture` to `ToString` or `string.Create` to get `-`.
- The prover assumes that the current culture's sign has 1 to 16 characters and no
  digits. A result that depends on this is `conditional` on the
  `Current culture number format`. Two calls in one check use the same sign.
- `Parse` returns the original number for text the same check made with
  `ToString` in the same culture. Parsing any other text is skipped.

### Matching a pattern

`Regex.IsMatch(text, pattern)` works with a literal pattern, with or without
`RegexOptions`. This precondition from
[TextPatterns.cs](../../tests/csharp/TextPatterns.cs) gives the length, the dash
and the kind of each character:

```csharp
[Prove] static bool Code(string s)
{
    Requires(Regex.IsMatch(s, @"^[A-Z]{2}-\d{4}\z"));
    return s.Length == 7 && s[2] == '-' && char.IsDigit(s[3]);
}
```

Two details of .NET patterns show up as counterexamples:

- `$` also matches before a final newline, so `"7\n"` matches `^[0-9]+$`. Use `\z`
  for the real end.
- `\d` accepts the digits of every script. Use `[0-9]` for ASCII digits.

A pattern can contain characters, classes, escapes, anchors and counts such as
`{3,8}`. At most one part can repeat without a limit, and then the pattern needs an
anchor at both ends. Groups, alternatives and patterns such as `^[a-z]+@[a-z]+$`
are skipped. A null input and an invalid pattern are reported as exceptions.

The result is `conditional` on the `Regex.IsMatch contract`, which assumes the
match finishes within the configured timeout.

### Searching for a character

- `IndexOf` searches forward from the start index, including that index.
  The default start is zero. A start equal to the length is valid.
- `LastIndexOf` searches backward from the start index, including that
  index. The default start is the last character. On an empty string
  it returns −1 for any starting index.
- Both searches compare UTF-16 code units and return −1 on a miss.
  On nonempty strings an invalid start throws `ArgumentOutOfRangeException`.
  For `IndexOf` on an empty string only zero is valid.
- `IndexOfAny(char[])` returns the first position matching any character
  in the array, or −1. A null array throws `ArgumentNullException`.
- Inside one level of `Contract.ForAll` or `Contract.Exists`, use
  `IndexOf(char)` and `LastIndexOf(char)` without a start index. For
  example, `text.IndexOf(text[i]) <= i` holds at each valid index.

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
doesn't depend on what counts as blank. An
[`Aggregate` rule](../business-rules.md#wire-an-aggregate-decision-to-its-fold)
keeps the full character check in the induction query. An undecided solver
query still leaves the proof open.

### Ordering text

`string.CompareOrdinal` orders text by its UTF-16 code units, and null comes first.
F#'s `compare`, `<` and the other operators use the same order for strings.

At the first difference, the result is the difference between the two characters.
When one text starts with the other, the magnitude can vary across .NET versions.
For two literals, the prover uses the exact result when the target and the
prover use the same CoreLib build. Otherwise rely on the sign for ordering.
For example, test `CompareOrdinal(a, b) < 0`. A call inside a quantified
predicate is skipped.

### Repeating text

Use `string.Concat(Enumerable.Repeat(unit, count))` in a spec to describe
`count` consecutive copies. A negative count throws at `Repeat`. Zero copies
produce the empty string. A null or empty string contributes no characters.
The prover checks the total length using wide arithmetic.

For a counted loop that fills a local `char[]`, use a helper that copies
the same string into the buffer at the current position and returns the
next position. For example, a caller can reserve one character on either
side of a repeated block.

```csharp
static int Write(string unit, char[] buffer, int position)
{
    unit.AsSpan().CopyTo(buffer.AsSpan(position));
    return position + unit.Length;
}
```

The loop must start its counter at zero, increment by one and stop at
a fixed nonnegative count. The initial cursor can be anywhere that leaves
room for the full repetition. The prover checks the actual span copy,
including its source, destination and offset, and the cursor increment.
At each step the written interval grows by one copy. Bytes outside that
interval retain their values from loop entry. A different write pattern
can leave inference inconclusive.

See the [padded buffer test](../../tests/csharp/RepeatedText.cs) and
[Decode String](../leetcode/decode-string.md). For fixed
syntax around symbolic payloads, build short pieces with two to four
arguments to `Concat`. The prover tracks literal positions in concatenations
of known length up to 64 UTF-16 code units. `char.ToString(c)` preserves
one code unit and `char.IsAsciiDigit(c)` checks exactly `0` through `9`.

### Splitting on one character

For `text.Split('.')` in C# or `text.Split '.'` in F#, the result is a fresh
array with between one and `text.Length + 1` entries. Each original entry is
non-null, has at most `text.Length` UTF-16 code units and contains no separator.
The separator can be a `char` parameter. Keep the default `StringSplitOptions.None`.
A null receiver throws `NullReferenceException`.

The [F# pattern match](../../tests/functions-fsharp/Split.fs) returns the
second part when there are exactly two parts. Either way the result fits
within the input length. For a literal of up to 64 code units and a constant
separator, the prover computes the parts, including empty entries. For
example, `".a.."` gives `["", "a", "", ""]`. A guard such as `text == "X.Y"`
can also fix the parts. The prover considers up to 16 short literals,
including those encountered after the split. Repeated splits of the same
input with the same separator start with matching counts and contents.
Writing to one array leaves the other unchanged.

For symbolic text the bounds alone cannot establish where the delimiters
occur. When a failure or the reachability of a precondition depends on a
split, the prover looks for an input with concrete parts. Missing a witness
leaves the check inconclusive unless the prover can rule out the whole
domain. If the input comes from `Regex.Replace`, the same witness must
reproduce the replacement and the split. An unrelated assertion can still
fail on any allowed input, even after reading and discarding the first part.

### Arrays and lists of strings

- Fresh `string[]` arrays support length, reads and writes.
- A list or array stores string references in the same way as a string field does,
  including nulls and duplicates.
- For array inputs the prover tracks length and nullness and supports
  [ordinal prefix queries](#ordinal-prefix-queries). Arrays returned by a
  contracted call have only length and nullness. Direct element access,
  identity comparisons and conversions to other array types are skipped
  for both kinds of arrays.
- `Contract.ForAll` and `Contract.Exists` can read elements of fresh string arrays
  and local string lists at the index they range over. They can test for null,
  compare text, and read lengths and characters.
- Comparing two whole stored strings at such an index checks length and contents.
  This can require a nested quantifier over the bytes of each pair.
- A substring or concatenation of variable length keeps its characters when it is
  stored in one of these collections.

See the [string sequence tests](../../tests/csharp/StringSequences.cs), and
[lists of strings](collections.md#lists-of-strings) for the supported list methods.

### Ordinal prefix queries

Use a separate spec to check an arbitrary row of a progressively filtered
string list. For example, after assuming a valid positive `depth` and a
non-null array of non-null strings, compute the reference row first.

```csharp
Prove.Assume(!Enumerable.Contains(keys, null!));
var prefix = word.Substring(0, depth);
var expected = keys.Order(StringComparer.Ordinal)
    .Where(k => k.StartsWith(prefix, StringComparison.Ordinal))
    .Take(limit).ToArray();
var rows = Lookup(keys, word);
return rows.Count == word.Length && rows[depth - 1].SequenceEqual(expected);
```

`Order` gives the same sequence of values each time it reads the same
unchanged input. A prefix selects one contiguous block in this ordering.
The empty prefix selects everything. Extending a prefix can only shrink
the block. Inside the old block the next character determines membership,
provided the string has another character. These facts use ordinal UTF-16
comparison. Culture-sensitive and case-insensitive predicates are skipped.

The prover can infer a forward character loop with two integer boundaries,
a fresh list of string rows and separate read-only helpers that advance
the left and retreat the right boundary. It checks the initial bounds,
each scan, progress and the slice appended at every step. The C# range
and F# `Array.sub` must copy from the ordered snapshot. The optional
`Take` limit can vary between inputs. Equal values can occur at different
positions, so different slice offsets alone cannot establish inequality.

If induction fails, a short execution on a concrete sample can confirm
a counterexample. An inconclusive retry leaves the claim open.
See [Search Suggestions](../leetcode/search-suggestions-system.md)
for both languages.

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
- **Computed strings.** The prover compares lengths and every UTF-16 unit
  of concatenations, substrings and character array copies. For example,
  once `a + "."` equals an input token, building `a + "."` again gives
  the same text. See [the repeated comparisons](../../tests/text-results-fsharp/Encoding.fs).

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

### Removing a range

On managed .NET, `s.Remove(start, count)` removes `count` UTF-16 code
units. The result has length `s.Length - count`. At each remaining index
`i`, read `s[i]` before `start` and `s[i + count]` from `start` onward.
For example, `"abcd".Substring(1).Remove(1, 1)` gives `"bd"`.

Check `0 <= start && start <= s.Length` and then
`0 <= count && count <= s.Length - start`. Adding the two arguments
first can overflow. An invalid range throws `ArgumentOutOfRangeException`.
A null receiver throws `NullReferenceException`. Removing nothing or
everything needs no allocation. Other removals allocate a string.
Use length and character checks when the count is symbolic, as with
[computed substrings](#substrings-and-concatenation).

A property of every character can survive an edit. Suppose
`Contract.ForAll` says every character in `s` is uppercase ASCII.
Then `s.Substring(1).Remove(start, 2) + "Z"` also has this property
for any valid cut. Before the cut, result position `i` reads `s[i + 1]`.
After the cut it reads `s[i + 3]`, except for the final literal `Z`.
For a fixed removal size the prover tries the original predicate at
these candidate positions, accounting for known slice and concatenation
offsets. The solver still has to check the ranges and the result.

See the [range tests](../../tests/csharp/Strings.cs) and
[string induction](../topics/recursion.md#string-induction).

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

## Integer conversions and bits

The [conversion checks](../../tests/framework-values/FrameworkValues.cs)
treat integer overloads of `Convert.ToByte`, `Convert.ToInt32` and the
other fixed-width integer conversions as checked casts. A value outside
the destination range throws `OverflowException`. `BitConverter.ToInt32`
reads four bytes in little-endian order. Check for a null array, an invalid
start index and insufficient remaining bytes separately.

For a `uint`, `BitOperations.LeadingZeroCount` and
`BitOperations.TrailingZeroCount` both return 32 on zero.
`BitOperations.Log2(0u)` returns zero.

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
- `BitConverter.SingleToInt32Bits(x)` reads all 32 bits of a `float`.
  For `x > 0f` the result is nonnegative. The weaker guard `x >= 0f` also
  admits negative zero, whose high bit is set.
- Arithmetic can produce a quiet NaN with any sign and payload (the spare bits inside a
  `NaN`). A rule that depends on those bits can fail.

`Math.Sign(double)` throws for NaN and returns zero for either signed zero.
`Math.Round(double, int)` supports constant arguments with 0 through 15
digits. For base-10 rounding with variable inputs, consider `decimal` if
its range and precision fit the application.

When a branch selects a computed coordinate, the prover keeps both the
floating-point expression and its bits. In [`move`](../../tests/fsharp/Numbers.fs),
each axis accepts a proposal only if the new position passes `clear`.
The final check can reuse those branch conditions even when both proposals
depend on the same time step.

### Unchecked casts to integers

For 32-bit and 64-bit integer targets, a cast truncates toward zero.
On ZeroCore and other targets without a known saturation rule, the prover
checks that the truncated value fits on every path to the cast. For example,
`x >= 1f && x < 12f` guarantees that `(int)x` is between 1 and 11.
Testing only `x < 1f || x >= 12f` to reject invalid inputs lets `NaN` through.

For a `float` to `int` cast, the prover can check the inputs to a calculation
and carry their bounds through addition, subtraction, multiplication and
branch choices. It rounds each step to `float`. In
[`MovedTile`](../../tests/zero/FloatingPoint.cs), each key bit is 0 or 1,
so the difference is between −1 and 1 for every key combination. With a
frame time from 0 to 50 ms, multiplying that difference by the time and
`0.003f` gives a step smaller than 0.16 in either direction. If the bounds
do not settle the cast, the prover checks the full expression.

If the value can be `NaN`, infinite or outside the range after truncation,
the prover skips the cast on these targets. With .NET 9 or later CoreLib,
it maps `NaN` to zero and clamps out-of-range values to the nearest endpoint.
See the [ZeroCore cast checks](../../tests/zero/FloatingPoint.cs).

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
