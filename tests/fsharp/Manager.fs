module Manager

open System.Diagnostics.Contracts

type Employee = { Id: int; Manager: Employee option }

let assign (employee: Employee) (manager: Employee) =
    if employee.Id = manager.Id then Error "self"
    else Ok { employee with Manager = Some manager }

[<Prove>]
let assignmentPolicy (employee: Employee) (manager: Employee) =
    match assign employee manager with
    | Error _ -> employee.Id = manager.Id
    | Ok updated ->
        match updated.Manager with
        | None -> false
        | Some m ->
            updated.Id = employee.Id && m.Id = manager.Id && m.Id <> updated.Id

// A symbolic Manager can be the employee itself, or another record for
// the same person. Reference inequality alone cannot enforce the policy.
[<ProveFails("returns false")>]
let selfReference (e: Employee) =
    match e.Manager with
    | None -> true
    | Some m -> not (obj.ReferenceEquals(m, e))

[<ProveFails("returns false")>]
let differentCopy (e: Employee) =
    match e.Manager with
    | None -> true
    | Some m -> obj.ReferenceEquals(m, e) || m.Id <> e.Id

let setManager (employee: Employee) (manager: Employee) =
    Contract.Requires(employee.Id <> manager.Id)
    { employee with Manager = Some manager }

[<ProveFails("breaks the Requires")>]
let badAssignment (e: Employee) = setManager e e

[<Prove>]
let keepManager (e: Employee) (id: int) =
    let copy = { e with Id = id }
    match e.Manager with
    | None -> Option.isNone copy.Manager
    | Some m ->
        match copy.Manager with
        | None -> false
        | Some n -> obj.ReferenceEquals(m, n) && m.Id = n.Id

[<ProveFails("returns false")>]
let laterArgument (x: Employee option) (e: Employee) =
    match x with
    | None -> true
    | Some m -> not (obj.ReferenceEquals(m, e))

type Decision = { Outcome: Result<Employee, string> }
type Audit = { Review: Result<int, Employee> }

[<Prove>]
let copyDecision (d: Decision) =
    let copy = { Outcome = d.Outcome }
    match d.Outcome with
    | Ok a ->
        match copy.Outcome with
        | Ok b -> obj.ReferenceEquals(a, b) && a.Id = b.Id
        | Error _ -> false
    | Error a ->
        match copy.Outcome with
        | Ok _ -> false
        | Error b -> a = b

[<Prove>]
let decide (e: Employee) (accept: bool) =
    let d = { Outcome = if accept then Ok e else Error "denied" }
    match d.Outcome with
    | Ok m -> accept && obj.ReferenceEquals(m, e)
    | Error text -> not accept && text = "denied"

[<ProveFails("returns false")>]
let failedReview (audit: Audit) =
    match audit.Review with
    | Ok _ -> true
    | Error e -> e.Id <> 0

[<ProveFails("returns false")>]
let zeroId (decision: Result<Employee, string>) =
    match decision with
    | Ok e -> e.Id <> 0
    | Error _ -> true

[<ProveFails("stores a null payload")>]
let invalidManager (e: Employee) =
    { e with Manager = Some Unchecked.defaultof<Employee> }

[<ProveFails("stores a null payload")>]
let defaultDecision () =
    { Outcome = Unchecked.defaultof<Result<Employee, string>> }

type Candidate = { Candidate: (Employee | null) option }

[<ProveFails("returns false")>]
let nullableManager (c: Candidate) =
    match c.Candidate with
    | None -> true
    | Some m -> not (isNull m)

type Numbers = { Count: int option; Flag: bool voption; Range: Result<int64,uint64> }

[<Prove>]
let numbers (count: int option) (flag: bool voption) (value: Result<int64,uint64>) =
    let n = { Count = count; Flag = flag; Range = value }
    n.Count = count && n.Flag = flag && n.Range = value

type Directory = { Id: int; Manager: Result<Directory, string> }

[<ProveFails("returns false")>]
let recursiveResult (entry: Directory) =
    match entry.Manager with
    | Error _ -> true
    | Ok m -> not (obj.ReferenceEquals(entry, m))

type Change = { mutable Decision: Result<Employee, Employee> }

[<Prove>]
let updateDecision (change: Change) (a: Employee) (b: Employee) (accept: bool) =
    let alias = change
    change.Decision <- if accept then Ok a else Error b
    match alias.Decision with
    | Ok e -> accept && obj.ReferenceEquals(a, e)
    | Error e -> not accept && obj.ReferenceEquals(b, e)

[<Prove>]
let caseTests (e: Employee) (d: Decision) (n: int voption) =
    let hasManager = match e.Manager with Some _ -> true | None -> false
    let accepted = match d.Outcome with Ok _ -> true | Error _ -> false
    let present = match n with ValueSome _ -> true | ValueNone -> false
    Option.isSome e.Manager = hasManager && Option.isNone e.Manager <> hasManager
    && Result.isOk d.Outcome = accepted && Result.isError d.Outcome <> accepted
    && ValueOption.isSome n = present && ValueOption.isNone n <> present

// A private representation lets every creator enforce the same invariant.
type Staff =
    private { Id: int; Manager: Staff option }

    [<ContractInvariantMethod>]
    member private e.Invariant() =
        Contract.Invariant(match e.Manager with None -> true | Some m -> m.Id <> e.Id)

    static member Create(id: int, manager: Staff option) =
        Contract.Requires(match manager with None -> true | Some m -> m.Id <> id)
        { Id = id; Manager = manager }

    [<ProveFails("breaks its invariant")>]
    static member Unchecked(id: int, manager: Staff option) =
        { Id = id; Manager = manager }

[<Prove>]
let validStaff (e: Staff) =
    match e.Manager with None -> true | Some m -> m.Id <> e.Id
