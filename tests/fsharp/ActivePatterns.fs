module ActivePatterns

open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let (|Even|Odd|) (n: int) =
    if n % 2 = 0 then Even else Odd

[<Prove>]
let parity (n: int) =
    match n with
    | Even -> n &&& 1 = 0
    | Odd -> n &&& 1 = 1

let (|Negative|Zero|Positive|) (n: int) =
    if n < 0 then Negative (int64 n)
    elif n = 0 then Zero
    else Positive n

[<Prove; NoThrow>]
let classifySign (n: int) =
    match n with
    | Negative x -> x = int64 n && x < 0L
    | Zero -> n = 0
    | Positive x -> x = n && x > 0

[<ProveFails("n = 0")>]
let missesZero (n: int) =
    match n with
    | Negative _ | Positive _ -> true
    | Zero -> false

let (|A|B|C|D|E|F|G|) (n: int) =
    match n with
    | 0 -> A | 1 -> B | 2 -> C | 3 -> D | 4 -> E | 5 -> F
    | _ -> G n

[<Prove>]
let sevenCases (n: int) =
    match n with
    | A -> n = 0 | B -> n = 1 | C -> n = 2
    | D -> n = 3 | E -> n = 4 | F -> n = 5
    | G x -> x = n && (n < 0 || n > 5)

[<Prove>]
let rebuildChoice (v: Choice<int, string, bool>) =
    let copy =
        match v with
        | Choice1Of3 n -> Choice1Of3 n
        | Choice2Of3 text -> Choice2Of3 text
        | Choice3Of3 flag -> Choice3Of3 flag
    copy = v

[<Prove>]
let choosePayload (first: bool) (x: int) (y: int) =
    let v = if first then Choice1Of2 x else Choice1Of2 y
    v = (Choice1Of2 (if first then x else y) : Choice<int,unit>)

[<Prove>]
let differentCases (n: int) =
    Choice1Of2 n <> Choice2Of2 n

[<ProveFails("returns false")>]
let ignoresPayload () =
    (Choice1Of2 1 : Choice<int,int>) = Choice1Of2 2

[<ProveFails("v.Choice4Of4 = 42")>]
let dropsLastCase (v: Choice<int, int, int, int>) =
    match v with
    | Choice4Of4 x -> x <> 42
    | _ -> true

[<ProveFails("v = null")>]
let missesNullChoice (v: Choice<int, int> | null) =
    match v with null -> false | _ -> true

[<Prove; NoThrow>]
let choiceText (v: Choice<int, string>) =
    match v with
    | Choice1Of2 _ -> true
    | Choice2Of2 text -> text.Length >= 0

[<ProveFails("v.Choice2Of2 = null")>]
let missesNullPayload (v: Choice<int, string | null>) =
    match v with
    | Choice2Of2 null -> false
    | _ -> true

[<ProveFails("v = Choice5Of5 ()")>]
let missesUnitCase (v: Choice<int, int, int, int, unit>) =
    match v with Choice5Of5 () -> false | _ -> true

[<NoAlloc>]
let readSixth (v: Choice<int, int, int, int, int, int>) =
    match v with
    | Choice6Of6 n -> n
    | _ -> 0

[<NoAlloc; ProveFails("allocates: calls Microsoft.FSharp.Core.FSharpChoice")>]
let allocatesChoice (x: int) = Choice1Of2 x : Choice<int,unit>

let (|Small|Large|) (n: int) =
    if n >= 10 then Large n
    elif n < 0 then Small (Choice1Of2 n)
    else Small (Choice2Of2 (int64 n))

[<Prove; NoThrow>]
let nestedPattern (n: int) =
    match n with
    | Small (Choice1Of2 x) -> x = n && x < 0
    | Small (Choice2Of2 x) -> x = int64 n && n >= 0 && n < 10
    | Large x -> n = x && x >= 10

[<Prove; NoThrow>]
let nestedChoice (v: Choice<Choice<int,string>,bool>) =
    match v with
    | Choice1Of2 (Choice1Of2 x) -> v = Choice1Of2 (Choice1Of2 x)
    | Choice1Of2 (Choice2Of2 text) -> text.Length >= 0 && v = Choice1Of2 (Choice2Of2 text)
    | Choice2Of2 b -> v = Choice2Of2 b

[<ProveFails("v.Choice1Of2.Choice2Of2 = 42")>]
let nestedWitness (v: Choice<Choice<bool,int>,int>) =
    match v with Choice1Of2 (Choice2Of2 42) -> false | _ -> true

[<ProveFails("v.Choice1Of2 = null")>]
let nullInner (v: Choice<Choice<int,int> | null, string>) =
    match v with Choice1Of2 null -> false | _ -> true

[<Prove>]
let distinctWrappers (n: int) =
    let x : Choice<int,unit> = Choice1Of2 n
    let y : Choice<int,unit> = Choice1Of2 n
    x = y && not (obj.ReferenceEquals(x, y))

[<Prove>]
let identityAfterJoin (a: Choice<int,int>) (b: Choice<int,int>) (first: bool) =
    let v = if first then a else b
    obj.ReferenceEquals(v, a) = (first || obj.ReferenceEquals(a, b))

[<ProveFails("returns false")>]
let inputsMayAlias (x: Choice<int,int>) (y: Choice<int,int>) =
    not (obj.ReferenceEquals(x, y))

[<Prove>]
let sharedChoice (x: Choice<Choice<int,int>,string>) (y: Choice<Choice<int,int>,string>) =
    not (obj.ReferenceEquals(x, y)) ||
    (x = y &&
     match x, y with
     | Choice1Of2 a, Choice1Of2 b -> obj.ReferenceEquals(a, b)
     | Choice2Of2 a, Choice2Of2 b -> obj.ReferenceEquals(a, b)
     | _ -> false)

type Ticket = { Id: int; Label: string }

let (|Issued|Denied|) (n: int) =
    if n >= 0 then Issued { Id = n; Label = "ok" } else Denied

[<Prove; NoThrow>]
let ticketPattern (n: int) =
    match n with
    | Issued t -> t.Id = n && t.Label = "ok"
    | Denied -> n < 0

[<Prove; NoThrow>]
let recordChoice (v: Choice<Ticket,int>) =
    match v with
    | Choice1Of2 t -> v = Choice1Of2 { Id = t.Id; Label = t.Label }
    | Choice2Of2 n -> v = Choice2Of2 n

[<ProveFails("returns false")>]
let recordDifference (n: int) =
    let v : Choice<Ticket,int> = Choice1Of2 { Id = n; Label = "a" }
    v = Choice1Of2 { Id = n; Label = "b" }

type Counter = { mutable Count: int }

[<Prove; NoThrow>]
let recordAlias (v: Choice<Counter,int>) (other: Counter) =
    match v with
    | Choice1Of2 c ->
        c.Count <- 1
        other.Count <- 2
        c.Count = (if obj.ReferenceEquals(c, other) then 2 else 1)
    | Choice2Of2 _ -> true

[<ProveFails("returns false")>]
let recordMayAlias (v: Choice<Counter,int>) (other: Counter) =
    match v with
    | Choice1Of2 c ->
        c.Count <- 1
        other.Count <- 2
        c.Count = 1
    | Choice2Of2 _ -> true

[<Prove>]
let sharedRecord (x: Choice<Counter,int>) (y: Choice<Counter,int>) =
    match x, y with
    | Choice1Of2 a, Choice1Of2 b ->
        a.Count <- 1
        b.Count <- 2
        (x = y) = obj.ReferenceEquals(a, b) &&
        (not (obj.ReferenceEquals(x, y)) || obj.ReferenceEquals(a, b))
    | _ -> true

[<CustomEquality; NoComparison>]
type Exceptional =
    { Code: int }
    override x.Equals(_: obj) = failwith "custom equality"
    override x.GetHashCode() = x.Code

[<NoThrow; ProveFails("skipped: F# choice requires structural equality")>]
let customEquality (x: Choice<Exceptional,int>) (y: Choice<Exceptional,int>) = x = y

[<Struct>]
type Coordinate = { X: int; Y: int64 }

[<Prove; NoThrow>]
let structChoice (v: Choice<Coordinate,int>) =
    match v with
    | Choice1Of2 p -> v = Choice1Of2 { X = p.X; Y = p.Y }
    | Choice2Of2 _ -> true

[<Prove>]
let nullableIdentity (v: Choice<int,int> | null) (w: Choice<string,int> | null) =
    obj.ReferenceEquals(v, w) = (isNull v && isNull w)

[<Prove>]
let freshComparedToInput (v: Choice<int,int>) (x: int) =
    not (LanguagePrimitives.PhysicalEquality v (Choice1Of2 x))

[<Prove>]
let nestedJoin (first: bool) (v: Choice<int,int>) (w: Choice<int,int>) =
    let outer = if first then Choice1Of2 v else Choice1Of2 w
    match outer with
    | Choice1Of2 inner -> LanguagePrimitives.PhysicalEquality inner (if first then v else w)
    | Choice2Of2 () -> false

[<ProveFails("v.Choice1Of2.Choice2Of2 = null")>]
let nullNestedString (v: Choice<Choice<int,string | null>,string>) =
    match v with Choice1Of2 (Choice2Of2 null) -> false | _ -> true

[<ProveFails("v.Choice1Of2 = null")>]
let nullRecord (v: Choice<Ticket | null, int>) =
    match v with Choice1Of2 null -> false | _ -> true

[<Prove>]
let nullableRecordJoin (flag: bool) (t: Ticket) =
    let v : Choice<Ticket | null, int> = if flag then Choice1Of2 t else Choice1Of2 null
    (v = Choice1Of2 null) = not flag

[<ReferenceEquality>]
type Handle = { Key: int }

[<Prove>]
let referenceRecord (x: Handle) (y: Handle) =
    let a : Choice<Handle,int> = Choice1Of2 x
    let b : Choice<Handle,int> = Choice1Of2 y
    (a = b) = obj.ReferenceEquals(x, y) && not (obj.ReferenceEquals(a, b))

[<ProveFails("skipped: F# choice record reference equality requires object identity")>]
let arrayReferenceRecord (xs: Handle array) =
    if xs.Length < 2 then true
    else
        let a : Choice<Handle,unit> = Choice1Of2 xs[0]
        let b : Choice<Handle,unit> = Choice1Of2 xs[1]
        a = b

[<ProveFails("skipped: F# choice record reference equality requires object identity")>]
let arrayReferenceLeft (xs: Handle array) (y: Handle) =
    xs.Length = 0 || (Choice1Of2 xs[0] : Choice<Handle,unit>) = Choice1Of2 y

[<ProveFails("skipped: F# choice record reference equality requires object identity")>]
let arrayReferenceRight (x: Handle) (ys: Handle array) =
    ys.Length = 0 || (Choice1Of2 x : Choice<Handle,unit>) = Choice1Of2 ys[0]

[<Prove; NoThrow>]
let manyRecordCases (v: Choice<Counter,Counter,Counter,Counter,Counter>) =
    match v with
    | Choice1Of5 c -> v = Choice1Of5 { Count = c.Count }
    | Choice2Of5 c -> v = Choice2Of5 { Count = c.Count }
    | Choice3Of5 c -> v = Choice3Of5 { Count = c.Count }
    | Choice4Of5 c -> v = Choice4Of5 { Count = c.Count }
    | Choice5Of5 c -> v = Choice5Of5 { Count = c.Count }

type Inner = Choice<Counter,string>
type Outer = Choice<Inner,unit>

[<Prove; NoThrow>]
let nestedAlias (outer: Outer) (direct: Inner) =
    match outer with
    | Choice1Of2 inner when obj.ReferenceEquals(inner, direct) ->
        match inner, direct with
        | Choice1Of2 a, Choice1Of2 b ->
            a.Count <- 1
            b.Count <- 2
            a.Count = 2 && obj.ReferenceEquals(a, b)
        | Choice2Of2 a, Choice2Of2 b -> obj.ReferenceEquals(a, b)
        | _ -> false
    | _ -> true

[<ProveFails("outer.Choice1Of2.Choice1Of2 = shared")>]
let nestedMayAlias (direct: Choice<Counter,int>) (outer: Outer) (shared: Counter) =
    match direct, outer with
    | Choice1Of2 a, Choice1Of2 (Choice1Of2 b) when obj.ReferenceEquals(a, shared) ->
        a.Count <- 1
        b.Count <- 2
        a.Count = 1
    | _ -> true

[<Prove; NoThrow>]
let optionalInner (v: Choice<Choice<int,string> | null,unit>) =
    match v with
    | Choice1Of2 null -> true
    | Choice1Of2 (Choice2Of2 text) -> text.Length >= 0
    | _ -> true

[<ProveFails("returns a null choice payload")>]
let nullChoiceReturn (x: int) : Choice<string,int> =
    Contract.Requires(x > 0)
    Choice1Of2 Unchecked.defaultof<string>

[<ProveFails("returns a null choice payload")>]
let nullNestedReturn (x: int) : Choice<Choice<int,string>,unit> =
    Contract.Requires(x > 0)
    Choice1Of2 (Choice2Of2 Unchecked.defaultof<string>)

let optionalChoiceReturn (x: int) : Choice<Choice<int,string | null>,unit> =
    Contract.Requires(x >= 0)
    if x = 0 then Choice2Of2 () else Choice1Of2 (Choice2Of2 null)

[<Prove; NoThrow>]
let choiceSymbolNames (x: Choice<int,int>) (x_id: string option) =
    match x, x_id with
    | Choice1Of2 n, Some s -> x = Choice1Of2 n && s.Length >= 0
    | _ -> true

[<ProveFails("returns false")>]
let sharedChoiceText (x: Choice<string,int>) (y: Choice<string,int>) =
    match x, y with
    | Choice1Of2 a, Choice1Of2 b when a = "test" && b = "test" ->
        obj.ReferenceEquals(x, y) || not (obj.ReferenceEquals(a, b))
    | _ -> true

[<ProveFails("returns false")>]
let distinctChoiceText (x: Choice<string,int>) (y: Choice<string,int>) =
    match x, y with
    | Choice1Of2 a, Choice1Of2 b when a = "test" && b = "test" ->
        obj.ReferenceEquals(a, b)
    | _ -> true

[<Struct>]
type Flagged = { Amount: int; Flag: bool }

[<Prove>]
let choiceFlag (x: Choice<Flagged,unit>) =
    match x with
    | Choice1Of2 p -> not (p.Flag && p.Flag <> true)
    | _ -> true

[<ProveFails("returns false")>]
let missesTrueFlag (x: Choice<Flagged,unit>) =
    match x with
    | Choice1Of2 p -> not p.Flag
    | _ -> true

[<Struct>]
type Envelope = { Id: int; Data: Flagged }

[<Prove>]
let nestedChoiceFlag (x: Choice<Choice<Envelope,int>,unit>) =
    match x with
    | Choice1Of2 (Choice1Of2 p) -> not (p.Data.Flag && p.Data.Flag <> true)
    | _ -> true

type FlagCell = { mutable Flag: bool }

[<Prove>]
let choiceRecordFlag (x: Choice<FlagCell,unit>) =
    match x with
    | Choice1Of2 p -> not (p.Flag && p.Flag <> true)
    | _ -> true

[<ProveFails("returns false")>]
let missesTrueRecordFlag (x: Choice<FlagCell,unit>) =
    match x with
    | Choice1Of2 p -> not p.Flag
    | _ -> true
