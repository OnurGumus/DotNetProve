module FieldFilters

open Effects
open MutableLists

[<Prove>]
let portfolioAt (portfolio: Portfolio) minimum i =
    let kept = portfolio.Accounts |> List.filter (fun a -> a.Tag > minimum)
    Prove.Assume(i >= 0 && i < kept.Length)
    kept.Length <= portfolio.Accounts.Length && kept.[i].Tag > minimum

// Repeated reads of Accounts must share the same list.
[<Prove>]
let portfolioFirst (portfolio: Portfolio) =
    Prove.Assume(portfolio.Accounts.Length > 0 && portfolio.Accounts.Head.Tag > 0)
    let kept = portfolio.Accounts |> List.filter (fun a -> a.Tag > 0)
    kept.Head.Tag <- 0
    portfolio.Accounts.Head.Tag = 0 && obj.ReferenceEquals(kept.Head, portfolio.Accounts.Head)

[<Prove>]
let portfolioAgain (portfolio: Portfolio) =
    Prove.Assume(portfolio.Accounts.Length = 1)
    let kept = portfolio.Accounts |> List.filter (fun a -> a.Tag > 0)
    let first = portfolio.Accounts.Head
    let original = first.Tag
    first.Tag <- 0
    let after = portfolio.Accounts |> List.filter (fun a -> a.Tag > 0)
    after.IsEmpty && (kept.IsEmpty = (original <= 0)) &&
    (kept.IsEmpty || kept.Head.Tag = 0)

[<ProveFails("returns false")>]
let portfolioAlias (portfolio: Portfolio) (other: Account) =
    Prove.Assume(portfolio.Accounts.Length = 1 && obj.ReferenceEquals(portfolio.Accounts.Head, other) &&
                 other.Tag = 1 && other.Balance = 0)
    let kept = portfolio.Accounts |> List.filter (fun a -> a.Tag = 1)
    other.Tag <- 0
    kept.Head.Tag = 1

type Book = { mutable Current: Account list; Archive: Account list; mutable Revision: int }

[<Prove>]
let portfolioReplace (book: Book) (replacement: Account list) =
    Prove.Assume(book.Current.Length > 0 && book.Current.Head.Tag > 0)
    Prove.Assume(replacement.Length = 1 && replacement.Head.Tag = 0)
    let original = book.Current.Head
    let saved = book.Current |> List.filter (fun a -> a.Tag > 0)
    book.Current <- replacement
    let current = book.Current |> List.filter (fun a -> a.Tag > 0)
    current.IsEmpty && obj.ReferenceEquals(saved.Head, original) &&
    not (obj.ReferenceEquals(saved.Head, book.Current.Head))

[<Prove>]
let portfolioArchive (book: Book) =
    Prove.Assume(book.Archive.Length > 0 && book.Archive.Head.Tag = 1)
    book.Current <- []
    book.Revision <- 1
    let kept = book.Archive |> List.filter (fun a -> a.Tag = 1)
    obj.ReferenceEquals(kept.Head, book.Archive.Head)

[<Prove>]
let savedFilter (book: Book) =
    Prove.Assume(book.Current.Length > 0 && book.Current.Head.Tag > 0)
    let first = book.Current.Head
    book.Current <- book.Current |> List.filter (fun a -> a.Tag > 0)
    first.Tag <- 0
    let again = book.Current |> List.filter (fun a -> a.Tag = 0)
    obj.ReferenceEquals(again.Head, first)

[<Prove>]
let portfolioCopy (portfolio: Portfolio) =
    Prove.Assume(portfolio.Accounts.Length > 0 && portfolio.Accounts.Head.Tag = 1)
    let copy = { Current = portfolio.Accounts; Archive = []; Revision = 0 }
    let kept = copy.Current |> List.filter (fun a -> a.Tag = 1)
    kept.Head.Balance <- 42
    portfolio.Accounts.Head.Balance = 42

[<ProveFails("returns false")>]
let portfolioReplacedAlias (book: Book) (replacement: Account list) =
    Prove.Assume(book.Current.Length = 0 && book.Archive.Length = 0 && book.Revision = 0)
    Prove.Assume(replacement.Length = 1 && replacement.Head.Tag = 1 && replacement.Head.Balance = 0)
    book.Current <- replacement
    let kept = book.Current |> List.filter (fun a -> a.Tag = 1)
    replacement.Head.Balance <- 42
    kept.Head.Balance = 0

type NullableBook = { Entries: (Account | null) list }

[<ProveFails("skipped: quantifying over F# lists of records")>]
let fieldFilterNullable (book: NullableBook) =
    book.Entries |> List.filter (fun a -> not (isNull a)) |> List.isEmpty

// A rejected element and the following match have the same prefix count.
// The second filter must only see the match.
[<Prove>]
let savedFilterRejected (book: Book) =
    Prove.Assume(book.Current.Length = 2)
    let a, b = book.Current.[0], book.Current.[1]
    Prove.Assume(a.Tag = 0 && b.Tag = 1)
    book.Current <- book.Current |> List.filter (fun x -> x.Tag = 1)
    a.Tag <- 2
    let again = book.Current |> List.filter (fun x -> x.Tag = 2)
    again.IsEmpty && obj.ReferenceEquals(book.Current.Head, b)

[<ProveFails("returns false")>]
let savedFilterShared (book: Book) =
    Prove.Assume(book.Current.Length = 1 && book.Archive.Length = 0 && book.Revision = 0)
    let first = book.Current.Head
    Prove.Assume(first.Tag = 1 && first.Balance = 0)
    book.Current <- book.Current |> List.filter (fun x -> x.Tag = 1)
    first.Tag <- 0
    let again = book.Current |> List.filter (fun x -> x.Tag = 0)
    again.IsEmpty

[<Prove>]
let portfolioBranch (book: Book) (replacement: Account list) replace =
    Prove.Assume(book.Current.Length = 1 && book.Current.Head.Tag = 1)
    Prove.Assume(replacement.Length = 1 && replacement.Head.Tag = 0)
    let saved = book.Current
    if replace then book.Current <- replacement
    let kept = book.Current |> List.filter (fun a -> a.Tag > 0)
    saved.Head.Tag = 1 && (kept.IsEmpty = replace) &&
    (if replace then obj.ReferenceEquals(book.Current.Head, replacement.Head)
     else obj.ReferenceEquals(kept.Head, saved.Head))

[<Prove>]
let portfolioClear (book: Book) =
    Prove.Assume(book.Current.Length > 0 && book.Current.Head.Tag = 1)
    let saved = book.Current |> List.filter (fun a -> a.Tag = 1)
    book.Current <- []
    let current = book.Current |> List.filter (fun a -> a.Tag = 1)
    current.IsEmpty && not saved.IsEmpty

[<ProveFails("returns false")>]
let portfolioBranchChanged (book: Book) replace =
    Prove.Assume(book.Current.Length = 1 && book.Current.Head.Tag = 1 && book.Current.Head.Balance = 0)
    Prove.Assume(book.Archive.Length = 0 && book.Revision = 0)
    if replace then book.Current <- book.Archive
    let kept = book.Current |> List.filter (fun a -> a.Tag = 1)
    not kept.IsEmpty
