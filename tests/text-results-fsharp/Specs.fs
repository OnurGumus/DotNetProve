module Names
open System
open System.Text.Json
open System.Text.RegularExpressions

let tooLong (name: string) = (Uri.EscapeDataString name).Length > 90

[<Prove>]
let shortNamesFit (name: string) =
    Prove.Assume(not (isNull name) && name.Length <= 10)
    not (tooLong name)

[<ProveFails("returns false")>]
let elevenCanExpand (name: string) =
    Prove.Assume(not (isNull name) && name.Length <= 11)
    not (tooLong name)

[<Prove>]
let escapedSegment (name: string) =
    Prove.Assume(not (isNull name))
    let part = Uri.EscapeDataString name
    part.Length >= name.Length && not (part.Contains '/')

[<Prove>]
let sameEscape (a: string) (b: string) =
    Prove.Assume(not (isNull a) && not (isNull b) && a = b)
    Uri.EscapeDataString a = Uri.EscapeDataString b

[<Prove>]
let literalEscape () = Uri.EscapeDataString("漢/") = "%E6%BC%A2%2F" && Uri.EscapeDataString("") = ""

[<ProveFails("null")>]
let nullEscape () = (Uri.EscapeDataString(null: string)).Length > 0

[<Prove>]
let cleaned (text: string) =
    Prove.Assume(not (isNull text))
    (Regex.Replace(text, "[0-9]+", "#")).Length >= 0

[<Prove>]
let consistent (text: string) =
    Prove.Assume(not (isNull text))
    Regex.Replace(text, "[0-9]+", "#") = Regex.Replace(text, "[0-9]+", "#")

[<ProveFails("invalid pattern")>]
let invalidPattern () = Regex.Replace("x", "[", "#") <> ""

[<ProveFails("null")>]
let nullText () = Regex.Replace(null, "[0-9]+", "#") <> ""

[<ProveFails("skipped: Regex.Replace requires literal")>]
let dynamicPattern (pattern: string) = Regex.Replace("123", pattern, "#") <> ""

[<ProveFails("returns false")>]
let unspecified (text: string) =
    Prove.Assume(not (isNull text))
    Regex.Replace(text, "[0-9]+", "#") = text

let jsonName (name: string) = JsonNamingPolicy.CamelCase.ConvertName name

[<Prove>]
let present (name: string) =
    Prove.Assume(not (isNull name))
    not (isNull (jsonName name))

[<Prove>]
let sameName (name: string) = jsonName name = jsonName name

[<Prove>]
let camelExamples () = jsonName "Title" = "title" && isNull (jsonName null)

[<ProveFails("returns false")>]
let camelChanged (name: string) =
    Prove.Assume(not (isNull name) && name.Length = 1)
    jsonName name = name

[<Throws(typeof<ArgumentNullException>)>]
let escapeNullAllowed (text: string) = Uri.EscapeDataString text

[<Prove>]
let allowed (text: string) (i: int) =
    Prove.Assume(not (isNull text) && text.Length <= 100)
    let encoded = Uri.EscapeDataString text
    if i >= 0 && i < encoded.Length then
        let c = encoded[i]
        ('0' <= c && c <= '9') || ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') ||
            c = '-' || c = '.' || c = '_' || c = '~' || c = '%'
    else true

[<ProveFails("skipped: Regex.Replace requires literal")>]
let dynamicReplacement (replacement: string) = Regex.Replace("123", "[0-9]+", replacement) <> ""

[<ProveFails("returns false")>]
let differentRules (text: string) =
    Prove.Assume(not (isNull text))
    Regex.Replace(text, "[0-9]+", "#") = Regex.Replace(text, "[0-9]+", "*")

[<ProveFails("skipped: ambiguous element type System.Text.Json.JsonNamingPolicy")>]
let otherPolicy (policy: JsonNamingPolicy) = policy.ConvertName("X") = "x"

[<ProveFails("skipped: reference identity of a framework text result")>]
let notInterned () = obj.ReferenceEquals(Uri.EscapeDataString("/"), "%2F")

[<Prove>]
let unrelated (a: string) (b: string) =
    let name = jsonName a
    isNull name || obj.ReferenceEquals(a, b) = obj.ReferenceEquals(b, a)

[<Prove>]
let ordinaryLiteral () =
    Uri.EscapeDataString("/") = "%2F" && obj.ReferenceEquals("%2F", "%2F")

[<ProveFails("skipped: reference identity of a framework text result")>]
let resultIdentity (a: string) =
    isNull a || obj.ReferenceEquals(jsonName a, a)

type SavedName = { Name: string }

[<ProveFails("skipped: reference identity of a framework text result")>]
let savedIdentity () =
    let saved = { Name = Uri.EscapeDataString("/") }
    obj.ReferenceEquals(saved.Name, "%2F")

let cut (text: string) = Regex.Replace(text, @"(\.[0-9]{7})[0-9]+", "$1")

[<Prove>]
let sevenDigitsStay () =
    cut "09:00:00.1234567" = "09:00:00.1234567" &&
    cut "09:00:00.123456789" = "09:00:00.1234567"

[<ProveFails("returns false")>]
let sixChangesSeven () =
    Regex.Replace("09:00:00.1234567", @"(\.[0-9]{6})[0-9]+", "$1") = "09:00:00.1234567"

[<Prove>]
let invariantReplace () =
    Regex.Replace("I", "i", "yes", RegexOptions.IgnoreCase ||| RegexOptions.CultureInvariant,
                  Regex.InfiniteMatchTimeout) = "yes"

[<ProveFails("skipped: framework text result inconclusive")>]
let cultureDependent () = Regex.Replace("I", "(?i)i", "yes") = "yes"

[<ProveFails("skipped: reference identity of a framework text result")>]
let replacedIdentity () = obj.ReferenceEquals(Regex.Replace("a", "a", "b"), "b")

[<Prove>]
let unescapedBound (text: string) =
    Prove.Assume(not (isNull text))
    let raw = Uri.UnescapeDataString text
    not (isNull raw) && raw.Length <= text.Length

[<Prove>]
let sameUnescaped (a: string) (b: string) =
    Prove.Assume(not (isNull a) && a = b)
    Uri.UnescapeDataString a = Uri.UnescapeDataString b

[<Prove>]
let unescapedLiteral () =
    Uri.UnescapeDataString "%E6%BC%A2%2F+" = "漢/+" &&
    Uri.UnescapeDataString "%zz" = "%zz"

[<ProveFails("null input")>]
let unescapeNull () = Uri.UnescapeDataString(null: string) = ""

[<ProveFails("returns false")>]
let unescapeKeepsSlash () = Uri.UnescapeDataString "%2F" = "%2F"

[<Prove>]
let upperKeepsLength (text: string) =
    isNull text || text.ToUpperInvariant().Length = text.Length

[<Prove>]
let sameInputSameResult (a: string) (b: string) =
    isNull a || a <> b || a.ToUpperInvariant() = b.ToUpperInvariant()

[<Prove>]
let lowerKeepsLength (text: string) =
    isNull text || text.ToLowerInvariant().Length = text.Length

[<Prove>]
let sameLower (a: string) (b: string) =
    isNull a || a <> b || a.ToLowerInvariant() = b.ToLowerInvariant()

[<Prove>]
let invariantCodes () =
    "abc".ToUpperInvariant() = "ABC" && "ABC".ToLowerInvariant() = "abc"

[<ProveFails("returns false")>]
let sameCase (text: string) =
    isNull text || text.ToUpperInvariant() = text.ToLowerInvariant()

[<MustThrow(typeof<NullReferenceException>)>]
let nullCase () = (null: string).ToLowerInvariant()

[<ProveFails("skipped: reference identity of a framework text result")>]
let caseIdentity () = obj.ReferenceEquals("abc".ToUpperInvariant(), "ABC")

[<Prove>]
let upperMatchesLiteral (a: string) =
    isNull a || a <> "abc" || a.ToUpperInvariant() = "abc".ToUpperInvariant()

[<Prove>]
let lowerMatchesLiteral (a: string) =
    isNull a || a <> "ABC" || "ABC".ToLowerInvariant() = a.ToLowerInvariant()

[<ProveFails("returns false")>]
let differentFromLiteral (a: string) =
    isNull a || a <> "a" || a.ToLowerInvariant() <> "A".ToLowerInvariant()
