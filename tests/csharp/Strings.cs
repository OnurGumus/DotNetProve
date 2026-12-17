// Strings: inputs, fields (an id each), literals, ==, Concat, Substring.
#nullable enable
using System;
using System.Diagnostics.Contracts;

public sealed class Visitor
{
    public string Name;
    public int Age;
    public Visitor(string name, int age) { Name = name; Age = age; }
}

public static class StringSpecs
{
    [Prove] static bool LenNonNeg(string s) => s.Length >= 0;
    [Prove] static bool MaybeNull(string? s) => s == null || s.Length >= 0;
    [Prove] static bool FirstChar(string s) { if (s.Length == 0) return true; return s[0] == s[0]; }
    [ProveFails("returns false")] static bool NotEmpty(string s) => s.Length > 0;
    [Prove] static bool Literal() => "abc".Length == 3;
    [Prove] static bool FieldLen(Visitor p) => p.Name.Length >= 0;
    [Prove] static bool Rename(Visitor p) { p.Name = "Bob"; return p.Name.Length == 3; }
    [Prove] static bool Same(Visitor p) { string n = p.Name; p.Age = 3; return (object)n == p.Name; }
    [Prove] static bool EqLit(string s) => s != "abc" || s.Length == 3;
    [Prove] static bool EqSelf(string s) => s == s;
    [Prove] static bool Empty(string? s) => !string.IsNullOrEmpty(s) || s is null || s.Length == 0;
}

public struct LabelTag { public string Label; public int N; }

public sealed class Named
{
    public string Name { get; }      // never null
    public string? Note;
    public Named(string name) { Name = name; }
}

public static class StringSpecs2
{
    [ProveFails("returns false")] static bool EqLitWrong(string s) => s != "abc" || s[0] == 'b';
    [Prove] static bool EqLitChar(string s) => s != "abc" || s[1] == 'b';
    [ProveFails("returns false")] static bool RefNotContent(string a, string b) => a != b || (object)a == (object)b;
    [Prove] static bool RefImpliesContent(string a, string b) => (object)a != (object)b || a == b;
    [ProveFails("returns false")] static bool LenSameNotEq(string a, string b) => a.Length != b.Length || a == b;
    // The starts and lengths are identical expressions, but the backing strings differ.
    [ProveFails("returns false")]
    static bool EqualSlices() => "east".Substring(1, 2) == "west".Substring(1, 2);
    [Prove] static bool ConcatLen(string a, string b) { Prove.Assume(a.Length < 1000 && b.Length < 1000); return (a + b).Length == a.Length + b.Length; }
    [Prove] static bool ConcatNull(string? a) { Prove.Assume(a == null || a.Length < 1000); return (a + "x").Length >= 1; }
    [Prove] static bool ConcatChar(string a) { Prove.Assume(a.Length < 1000); return (a + "!")[a.Length] == '!'; }
    // .NET's longest string: a + "!" may be past it.
    [ProveFails("makes a string longer than .NET allows")] static bool ConcatTooLong(string a) => (a + "!").Length > 0;
    [ProveFails("returns false")] static bool ConcatWrong(string a) { Prove.Assume(a.Length < 1000); return (a + "!")[0] == '!'; }
    [Prove] static bool Sub(string s) { if (s.Length < 3) return true; string t = s.Substring(1, 2); return t.Length == 2 && t[0] == s[1]; }
    [ProveFails("takes a substring out of range")] static bool SubBad(string s) => s.Substring(2).Length >= 0;
    [Prove] static bool Pick(bool c, string a) { string s = c ? a : "zz"; return s == null || s.Length >= 0; }
    [Prove] static bool PickLit(bool c) { string s = c ? "a" : "bcd"; return s.Length is 1 or 3; }
    [Prove] static bool Empty() => string.Empty.Length == 0;
    [Prove] static bool InStruct(LabelTag t) => t.Label == null || t.Label.Length >= 0;
    [Prove] static bool StructKeeps(int n) { var t = new LabelTag { Label = "hi", N = n }; return t.Label.Length == 2; }
    [Prove] static bool NonNullField(Named x) => x.Name.Length >= 0;
    [ProveFails("reads the Length of null")] static bool MaybeNullField(Named x) => x.Note!.Length >= 0;
    [ProveFails("reads the Length of null")] static bool NullArg(string? s) => s!.Length >= 0;
    [Prove] static bool StoreThenEq(Named x, string s) { x.Note = s; return x.Note == s; }
    [ProveFails("returns false")] static bool TwoInputs(string a, string b) => a == b;
    [Prove] static bool StoreMade(Named x, string s) { Prove.Assume(s.Length < 1000); x.Note = s + "!"; return x.Note.Length == s.Length + 1; }
    [Prove] static bool StoreShort(Named x) { string ab = "ab"; x.Note = ab + "c"; return x.Note == "abc"; }
    [ProveFails("returns false")] static bool StoreMadeText(Named x, string s) { Prove.Assume(s.Length > 0 && s.Length < 1000); x.Note = s + "!"; return x.Note[s.Length] == (char)33; }
}

public static class StringSpecs3
{
    // Two strings of unknown length: equal means equal chars, read after or before.
    [Prove] static bool EqualChars(string a, string b) => a.Length == 0 || a != b || a[0] == b[0];
    [Prove] static bool ReadFirst(string a, string b, int k) { if (k < 0 || k >= a.Length) return true; char c = a[k]; return a != b || b[k] == c; }
    [ProveFails("returns false")] static bool UnequalChars(string a, string b) => a.Length == 0 || b.Length == 0 || a == b || a[0] != b[0];
}

// A string a contracted method returns: any at the call, what it returned in its own proof.
public static class StringResults
{
    public static string Greet(string name)
    {
        Contract.Requires(name.Length < 100);
        Contract.Ensures(Contract.Result<string>().Length == name.Length + 3);
        return "Hi " + name;
    }
    [Prove] static bool UsesGreet(string n) { if (n.Length >= 100) return true; return Greet(n).Length > 2; }
    public static string? Find(int k) { Contract.Ensures(k >= 0 || Contract.Result<string?>() == null); return k >= 0 ? "x" : null; }
    [Prove] static bool UsesFind() => Find(-1) == null;
}
public static class StringResults2
{
    [ProveFails("returns false")] static bool GreetNull(string n) { if (n.Length >= 100) return true; return StringResults.Greet(n) == "Hi"; }
    [Prove] static bool GreetNonNull(string n) { if (n.Length >= 100) return true; return StringResults.Greet(n) != null; }
    [ProveFails("breaks its Ensures")] public static string Bad(string n) { Contract.Requires(n.Length < 1000); Contract.Ensures(Contract.Result<string>().Length == n.Length); return n + "!"; }
}

public static class StringReview
{
    // An id-less comparison first, then one of two ids.
    [Prove] static bool MadeThenInputs(string a, string b) { Prove.Assume(a.Length < 1000 && b.Length < 1000); return (a + "x") == (b + "x") || a == b || true; }
    // Paths join before the strings are used: they keep their ids.
    [Prove] static bool AfterJoin(string a, string b, int k, bool c)
    {
        int j = c ? 1 : 2;
        if (k < 0 || k >= a.Length) return true;
        char ch = a[k];
        return j > 0 && (a != b || b[k] == ch);
    }
    [Prove] static bool StoreAfterJoin(Named x, string s, bool c) { int j = c ? 1 : 2; x.Note = s; return j > 0 && x.Note == s; }
    [Prove] static bool RefAfterJoin(string a, string b, bool c) { int j = c ? 1 : 2; return j > 0 && ((object)a != (object)b || a == b); }
    // Chars read through Substring.
    [Prove] static bool ThroughSubstring(string a, string b) => a.Length < 2 || a != b || a.Substring(1)[0] == b.Substring(1)[0];
}

public sealed class Guest
{
    public readonly string Name;
    public readonly int Version;
    public Guest(string name) { Name = name; Version = 2; }
}
public sealed class GuestBook { public Guest? Last; }

public static class StringReview2
{
    // Literals are interned: one text, one string.
    [Prove] static bool Interned() => (object)"ab" == (object)"ab";
    [Prove] static bool PickedLiteral(bool c) => (object)(c ? "a" : "b") != (object)"a" || c;
    // An object met in a field, of a class whose constructor takes a
    // string, still gets the facts its constructors give readonly fields.
    [Prove] static bool GuestVersion(GuestBook b) => b.Last == null || b.Last.Version == 2;
    [SeparateInputs] public static void Fill(Span<byte> d, string a, string b) { Contract.Requires(true); if (d.Length > 0) d[0] = (byte)(a.Length + b.Length); }
    [Prove] static bool SameStringTwice(byte[] buf, string s) { Fill(buf, s, s); return true; }
}


// A constructor's replay takes any string, null too: code that isn't proved
// can pass null to a `string` parameter.
public sealed class NoteHolder { public readonly string? Note; public NoteHolder(string note) { Note = note; } }
public sealed class NoteHolderBox { public NoteHolder? H; }
// Every constructor leaves Name null (a warning only): such objects exist.
public sealed class Unnamed
{
    public readonly string Name;
    public readonly int N;
    [ProveFails("leaves non-null field Unnamed::Name null")]
    public Unnamed() { N = 1; }
}
public sealed class UnnamedBox { public Unnamed? B; }

public static class StringReview3
{
    [ProveFails("returns false")] static bool NoteNonNull(NoteHolderBox b) => b.H == null || b.H.Note != null;
    [ProveFails("returns false")] static bool Vacuous(UnnamedBox x) => x.B == null;
    // A literal longer than 64 chars: equal strings have equal chars too.
    [Prove] static bool LongLiteral(string s) => s != "a123456789012345678901234567890123456789012345678901234567890123456789" || s[0] == 'a';
}

public static class StringReview4
{
    // A string read in a ForAll's lambda, not at its index: kept.
    [Prove] static bool NameInForAll(Named x, int n) => n < 0 || n > x.Name.Length || Contract.ForAll(0, n, i => x.Name.Length > i);
    // Equal strings have equal chars at the lambda's index too.
    [Prove]
    static bool AllEq(string a, string b) => a != b || Contract.ForAll(0, a.Length, i => a[i] == b[i]);
    // A literal meets null where paths join: still the literal.
    [Prove] static bool LiteralOrNull(bool c) { string? s = c ? "x" : null; return (object?)s == (object)"x" || !c; }
    // One made string stored twice: one string.
    [Prove] static bool StoredTwice(Named x, Named y, string s) { Prove.Assume(s.Length < 1000); string t = s + "!"; x.Note = t; y.Note = t; return (object?)x.Note == (object?)y.Note; }
}

public static class StringReview5
{
    // Two Substrings alike are two strings.
    [ProveFails("returns false")]
    static bool TwoSubstrings(Named x, Named y, string s) { if (s.Length < 3) return true; x.Note = s.Substring(1, 2); y.Note = s.Substring(1, 2); return (object?)x.Note == (object?)y.Note; }
    // A field read again: equal strings still have equal chars.
    [Prove] static bool FieldsReadAgain(Visitor p, Visitor q) => p.Name.Length == 0 || p.Name != q.Name || p.Name[0] == q.Name[0];
    // A ForAll reading chars at its index, before or after a comparison.
    [Prove] static bool ForAllThenEq(string a, string b) => Contract.ForAll(0, a.Length, i => a[i] >= 0) && (a == b || a != b);
    [Prove] static bool EqThenForAll(string a, string b) => (a == b || a != b) && Contract.ForAll(0, a.Length, i => a[i] >= 0);
    // A field holding an input's string is named by it.
    [ProveFails("returns false")] static bool SameAsInput(Named x, string s) { x.Note = s; return s.Length > 0; }
}

public static class StringReview6
{
    // null met with a string at a join is null where it is: not the string.
    [ProveFails("returns false")]
    static bool NullOrSame(string s, int n) => n <= 0 || Contract.ForAll(0, n, i => (object?)(i == 0 ? null : s) == (object)s);
    [ProveFails("returns false")]
    static bool NullOrSameHere(string s, bool c) => (object?)(c ? null : s) == (object)s;
    // A made string stored before and after a join: one string.
    [Prove] static bool StoredAcrossJoin(Named x, Named y, string s, bool c)
    {
        Prove.Assume(s.Length < 1000);
        string t = s + "!";
        x.Note = t;
        int k = c ? 1 : 2;
        y.Note = t;
        return k > 0 && (object?)x.Note == (object?)y.Note;
    }
}

public static class StringReview7
{
    // Two Substrings alike, joined: still two strings. (The joined one gets an
    // id of its own when stored, even where it is t1: the counterexample may
    // show c = true, a false failure the README names.)
    [ProveFails("returns false")]
    static bool SubstringsJoined(Named x, Named y, string s, bool c)
    {
        if (s.Length < 3) return true;
        string t1 = s.Substring(1, 2), t2 = s.Substring(1, 2);
        x.Note = t1;
        y.Note = c ? t1 : t2;
        return (object?)x.Note == (object?)y.Note;
    }
    // A field holding a literal shows its text.
    [ProveFails("returns false")] static bool LiteralShown(Named x) { x.Note = "abc"; return x.Note.Length == 4 || x.Name != "abc"; }
}

public sealed class NoteBox { public string? Note; }

public static class StringReview8
{
    // Equality is symmetric and transitive, through fields too.
    [Prove] static bool Symmetric(NoteBox x, string a, string b) { x.Note = a; return a != b || x.Note == b; }
    [Prove] static bool SymmetricFlipped(NoteBox x, string a, string b) { if (a != b) return true; x.Note = a; return b == x.Note; }
    [Prove] static bool Transitive(string a, string b, string c) => a != b || b != c || a == c;
    [Prove] static bool TransitiveChars(string a, string b, string c) => a.Length == 0 || a != b || b != c || a[0] == c[0];
    // A long literal through a field.
    [Prove] static bool LongLiteralField(NoteBox x, string s)
    {
        if (s != "a123456789012345678901234567890123456789012345678901234567890123456789") return true;
        x.Note = s;
        return x.Note == "a123456789012345678901234567890123456789012345678901234567890123456789";
    }
    // A made string stored is equal to itself read back.
    [Prove] static bool MadeReadBack(NoteBox x, string s) { Prove.Assume(s.Length < 1000); string t = s + "!"; x.Note = t; return x.Note == t; }
    // Chars read in a ForAll's lambda of equal strings.
    [Prove] static bool EqualInForAll(string a, string b) => a != b || Contract.ForAll(0, a.Length, i => a[i] == b[i]);
}

public struct DefaultableTag
{
    public string Label;
    // default(DefaultableTag).Ok() throws: Label is null there.
    [ProveFails("reads the Length of null")] public bool Ok() => Label.Length >= 0;
}

public static class StringReview11
{
    // As .NET: the whole string, and a string plus "", are the string itself.
    [Prove] static bool WholeSubstring(NoteBox x, string s) { Prove.Assume(s.Length > 0); x.Note = s.Substring(0); return (object?)x.Note == (object)s; }
    [Prove] static bool PlusEmpty(NoteBox x, string s) { Prove.Assume(s.Length > 0); x.Note = s + ""; return (object?)x.Note == (object)s; }
    [Prove] static bool AllEmpty(string? s) { Prove.Assume(s == null); return (object)(s + "") == (object)""; }
}

public static class StringReview12
{
    // An empty string other than "" (string.Copy("")): Substring(0) and Concat
    // give "", not it.
    [ProveFails("returns false")] static bool WholeOfEmpty(NoteBox x, string s) { x.Note = s.Substring(0); return (object?)x.Note == (object)s; }
    [Prove] static bool WholeOfNonEmpty(NoteBox x, string s) { if (s.Length == 0) return true; x.Note = s.Substring(0); return (object?)x.Note == (object)s; }
    // (C# compiles s + "" to s ?? "": Concat is called by hand.)
    [Prove] static bool EmptyGivesEmpty(string s) { if (s.Length != 0) return true; return (object)string.Concat(s, "") == (object)""; }
}

public sealed class Sized
{
    public readonly string Label;
    public readonly int Len;
    public readonly int N;
    public Sized(string s) { Label = s.Substring(0); Len = s.Length; N = 1; }
}
public sealed class SizedBox { public Sized? T; }

public static class StringReview13
{
    // A constructor that uses its string (which may throw) still gives its
    // readonly fields' facts: a throw makes no object.
    [Prove] static bool SizedN(SizedBox b) => b.T == null || b.T.N == 1;
}

public sealed class Tok { public readonly char H; public Tok(string s) { H = s[s.Length]; } }
public sealed class TokBox { public Tok? T; public int N; }

public static class StringReview14
{
    // A constructor that always throws makes no object, but reading the
    // field mustn't make every spec true.
    [ProveFails("returns false")] static bool NoVacuity(TokBox b) { var t = b.T; return b.N > 0; }
    // A made string met with itself (null on one side) is still itself.
    [Prove] static bool SelfJoin(NoteBox x, NoteBox y, string s, bool c, bool d)
    {
        Prove.Assume(s.Length < 1000);
        string t = s + "!";
        string? u = c ? t : null;
        string? w = d ? t : u;
        x.Note = t;
        y.Note = w;
        return w == null || (object?)x.Note == (object?)y.Note;
    }
}

public sealed class Tok2
{
    public readonly char H;
    public readonly int N;
    public Tok2(string s) { H = s[s.Length]; N = 1; }
    public Tok2() { H = 'x'; N = 1; }
}
public sealed class Tok2Box { public Tok2? T; }

public static class StringReview15
{
    // One constructor always throws: the other's facts still hold.
    [Prove] static bool OtherCtorKept(Tok2Box b) => b.T == null || b.T.N == 1;
    // An empty Substring is "".
    [Prove] static bool EmptySubstring(string s) { if (s.Length < 2) return true; return (object)s.Substring(1, 0) == (object)""; }
    // A long literal met with null keeps its text.
    [Prove] static bool LongLiteralOrNull(bool c)
    {
        string? s = c ? "0123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789q" : null;
        return s is null || s[280] == 'q';
    }
}

public static class StringReview16
{
    // A made string met with null at a join, stored: its facts don't hold
    // where it is null (an empty s would make its length -1).
    [ProveFails("returns false")] static bool NullJoinStore(NoteBox b, string s)
    {
        string? t = null;
        int n = 0;
        if (s.Length > 0) { t = s.Substring(1); b.Note = t; n = b.Note.Length; }
        b.Note = t;
        return s.Length > 0;
    }
    // A Substring that may throw, stored and compared: the comparison's
    // facts don't hide the throw (on its path the length would be -1).
    [ProveFails("takes a substring out of range")] static bool SubStoreEq(NoteBox x, string s)
    {
        string t = s.Substring(1);
        x.Note = t;
        return x.Note == t;
    }
    // The same for a Concat that may overflow (proved falsely before).
    [ProveFails("makes a string longer than .NET allows")] static bool ConcatStoreEq(NoteBox x, string s, string r)
    {
        string t = s + r;
        x.Note = t;
        return x.Note == t;
    }
    // A made string stored is the one read back, by reference too.
    [Prove] static bool StoredMadeSame(NoteBox x, string s)
    {
        Prove.Assume(s.Length < 1000);
        string t = s + "!";
        x.Note = t;
        return (object)t == (object)x.Note!;
    }
    // Substring(0) of a stored made string: that string.
    [Prove] static bool StoredMadeSubstring(NoteBox x, NoteBox y, string s)
    {
        Prove.Assume(s.Length < 1000);
        string t = s + "!";
        x.Note = t;
        y.Note = t.Substring(0);
        return (object)x.Note == (object)y.Note;
    }
}

public static class StringReview17
{
    // A comparison of strings from outside a ForAll, in its body: said on
    // the path that called it, not skipped.
    [Prove] static bool EqInForAll(string a, string b, int n) => n <= 0 || a != b || Contract.ForAll(0, n, i => a == b);
    [Prove] static bool ForAllSame(string a, string b) => Contract.ForAll(0, 1, i => a == b) == (a == b);
    // Not proved by it: one index's body says nothing of the rest.
    [ProveFails("returns false")] static bool ForAllNotEq(string a, string b) => Contract.ForAll(0, 1, i => a == b);
}

public static class StringSearchSpecs
{
    [Prove] static bool FirstInSuffix(string text, char value, int start)
    {
        Contract.Requires(start >= 0 && start <= text.Length);
        int p = text.IndexOf(value, start);
        return (p == -1 || (p >= start && p < text.Length && text[p] == value)) &&
            Contract.ForAll(start, p < 0 ? text.Length : p, j => text[j] != value);
    }

    [Prove] static bool SearchAtEnd(string text, char c) => text.IndexOf(c, text.Length) == -1;
    [Prove] static bool SearchUtf16() => "a\0b\0".IndexOf('\0') == 1 &&
        "a😀b😀".IndexOf('\ude00', 3) == 5;
    [Prove] static bool SearchSlice() => "abaac".Substring(1, 3).IndexOf('a') == 1;
    [ProveFails("returns false")] static bool SearchWrongHit() => "abaca".IndexOf('a', 1) == 4;
    [ProveFails("returns false")] static bool SearchWrongMiss() => "abc".IndexOf('b') == -1;
    [ProveFails("returns false")] static bool SearchAlwaysFound() => "abc".IndexOf('z') >= 0;
    [ProveFails("starts IndexOf out of range")] static int SearchBeforeStart() => "abc".IndexOf('a', -1);
    [ProveFails("starts IndexOf out of range")] static int SearchAfterEnd() => "abc".IndexOf('a', 4);
    [ProveFails("null")] static int SearchNull(string? text) => text!.IndexOf('a');
    [ProveFails("indexes a string out of range")]
    static void SearchBadInvariant(string text)
    {
        for (int i = 0; i < text.Length; i++)
        {
            Prove.Invariant(i >= 0 && i <= text.Length && text[i] == text[i]);
            Prove.Decreases((long)text.Length - i);
        }
    }

    [ProveFails("skipped: String.IndexOf inside a quantified predicate")]
    static bool QuantifiedSearch(string text) => Contract.ForAll(0, text.Length, i => text.IndexOf(text[i]) <= i);
    [ProveFails("skipped: System.String::LastIndexOf(Char)Int32")]
    static int UnsupportedLastIndex(string text, char c) => text.LastIndexOf(c);
}
