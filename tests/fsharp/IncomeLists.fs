module IncomeLists

type Income = Freelancer of decimal | Salary of decimal
type Person = { Name: string; Incomes: Income list }

let amount = function
    | Freelancer value | Salary value -> value

let total person = List.sumBy amount person.Incomes
let eligible people = people |> List.filter (fun p -> total p <= 10_000m)

[<Prove>]
let mixedAtLimit () =
    let p = { Name = "Ada"; Incomes = [ Salary 7_000m; Freelancer 3_000m ] }
    not (List.isEmpty (eligible [p]))

[<Prove>]
let mixedAboveLimit () =
    let p = { Name = "Ben"; Incomes = [ Salary 7_000m; Freelancer 3_000.01m ] }
    List.isEmpty (eligible [p])

[<Prove>]
let noIncome () =
    let p = { Name = "Cem"; Incomes = [] }
    not (List.isEmpty (eligible [p]))

[<ProveFails("overflows (decimal arithmetic)")>]
let incomeOverflow () =
    let p = { Name = "Dee"; Incomes = [ Salary System.Decimal.MaxValue; Freelancer 1m ] }
    List.isEmpty (eligible [p])

let inRange income =
    let value = amount income
    value >= 0m && value <= 100_000m

let valid p = List.forall inRange p.Incomes

[<Prove>]
let nonnegativeTotal (p: Person) =
    Prove.Assume(valid p)
    total p >= 0m

[<Prove>]
let boundedTotal (p: Person) =
    Prove.Assume(valid p)
    total p <= decimal p.Incomes.Length * 100_000m

[<ProveFails("returns false")>]
let tooLowPerIncome (p: Person) =
    Prove.Assume(valid p)
    total p <= decimal p.Incomes.Length * 99_999m

[<Prove>]
let incomeFold (incomes: Income list) =
    Prove.Assume(List.forall inRange incomes)
    List.fold (fun sum i -> sum + amount i) 0m incomes >= 0m

[<Prove>]
let sameOrderedTotal (p: Person) =
    Prove.Assume(valid p)
    total p = List.fold (fun sum i -> sum + amount i) 0m p.Incomes

[<Prove>]
let monotoneTotal (p: Person) (income: Income) =
    Prove.Assume(p.Incomes.Length < System.Int32.MaxValue)
    Prove.Assume(valid p && inRange income)
    let updated = { p with Incomes = income :: p.Incomes }
    total updated >= total p

[<ProveFails("returns false")>]
let strictlyIncreases (p: Person) (income: Income) =
    Prove.Assume(p.Incomes.Length = 0)
    Prove.Assume(inRange income)
    let updated = { p with Incomes = income :: p.Incomes }
    total updated > total p

[<ProveFails("list exceeds Int32 length")>]
let noRoomToPrepend (p: Person) (income: Income) =
    Prove.Assume(p.Incomes.Length = System.Int32.MaxValue)
    (income :: p.Incomes).Length > p.Incomes.Length

let wrongAmount = function Salary s -> s | Freelancer f -> -f

[<ProveFails("returns false")>]
let subtractsFreelance (p: Person) =
    Prove.Assume(valid p)
    List.sumBy wrongAmount p.Incomes >= 0m

[<ProveFails("returns false")>]
let subtractsInFold (p: Person) =
    Prove.Assume(valid p)
    let sum =
        List.fold (fun acc i ->
            match i with
            | Salary s -> acc + s
            | Freelancer f -> acc - f) 0m p.Incomes
    sum >= 0m

// A possible total in the induction bounds alone cannot refute a claim.
[<ProveFails("skipped: fold invariant inconclusive")>]
let unreachableTotal (p: Person) =
    Prove.Assume(p.Incomes.Length = 9)
    Prove.Assume(List.forall (fun i -> amount i = 0.5m) p.Incomes)
    total p = 4.5m

[<Prove>]
let eligibleTotals (people: Person list) =
    Prove.Assume(List.forall valid people)
    eligible people |> List.forall (fun p -> total p <= 10_000m)

[<Prove>]
let correctFilter (people: Person list) =
    Prove.Assume(List.forall valid people)
    Prove.IsFilterOf(people, eligible people, fun p -> total p <= 10_000m)

[<ProveFails("returns false")>]
let dropsEveryone (people: Person list) =
    Prove.Assume(List.forall valid people)
    Prove.IsFilterOf(people, [], fun p -> total p <= 10_000m)

[<ProveFails("returns false")>]
let dropsBoundary (people: Person list) =
    Prove.Assume(List.forall valid people)
    let selected = List.filter (fun p -> total p < 10_000m) people
    Prove.IsFilterOf(people, selected, fun p -> total p <= 10_000m)

[<ProveFails("returns false")>]
let includesTooMuch (people: Person list) =
    Prove.Assume(List.forall valid people)
    let selected = List.filter (fun p -> total p <= 10_001m) people
    Prove.IsFilterOf(people, selected, fun p -> total p <= 10_000m)

[<Prove>]
let nineIncomeTotals (people: Person list) =
    Prove.Assume(people.Length > 0)
    Prove.Assume(List.forall (fun p -> p.Incomes.Length = 9) people)
    Prove.Assume(List.forall (fun p -> List.forall inRange p.Incomes) people)
    eligible people |> List.forall (fun p -> total p <= 10_000m)

[<ProveFails("returns false")>]
let looseCutoff (people: Person list) =
    Prove.Assume(List.forall valid people)
    people |> List.filter (fun p -> total p <= 10_001m)
           |> List.forall (fun p -> total p <= 10_000m)

[<Prove>]
let allZeroTotals (people: Person list) =
    Prove.Assume(List.forall (fun p -> p.Incomes.Length = 9) people)
    Prove.Assume(List.forall (fun p -> List.forall (fun i -> amount i = 0m) p.Incomes) people)
    people |> List.forall (fun p -> total p = 0m)

let atMostTwo p =
    let xs = p.Incomes
    xs.Length <= 2
    && (xs.Length = 0 || inRange xs.[0])
    && (xs.Length < 2 || inRange xs.[1])

[<Prove>]
let twoIncomeTotals (people: Person list) =
    Prove.Assume(List.forall atMostTwo people)
    eligible people |> List.forall (fun p -> total p <= 10_000m)

let inlineTotal p =
    p.Incomes |> List.sumBy (function Freelancer fee -> fee | Salary pay -> pay)

[<Prove>]
let incomeOrNone (people: Person list) =
    Prove.Assume(people |> List.forall (fun p -> p.Incomes.Length <= 1))
    eligible people |> List.forall (fun p -> inlineTotal p <= 10_000m)

[<ProveFails("returns false")>]
let looseThreshold (people: Person list) =
    Prove.Assume(people.Length = 1)
    Prove.Assume(people |> List.forall (fun p -> p.Incomes.Length <= 1))
    people |> List.filter (fun p -> total p <= 10_001m)
           |> List.forall (fun p -> total p <= 10_000m)

[<Prove>]
let oneIncome (incomes: Income list) =
    Prove.Assume(incomes.Length = 1)
    List.sumBy amount incomes = amount incomes.Head

[<Prove>]
let salarySubsequence (xs: Income list) =
    Prove.Assume(xs.Length = 1)
    let matches = match xs.Head with Salary pay -> pay = 1m | Freelancer _ -> false
    Prove.IsSubsequenceOf(xs, [Salary 1m]) = matches &&
    Prove.IsSubsequenceOf([Salary 1m], xs) = matches

[<Prove>]
let freelancerFilter (xs: Income list) =
    Prove.Assume(xs.Length = 1)
    let matches = match xs.Head with Freelancer fee -> fee = 2m | Salary _ -> false
    Prove.IsFilterOf(xs, [Freelancer 2m], fun _ -> true) = matches

[<ProveFails("returns false")>]
let wrongIncomeCase (xs: Income list) =
    Prove.Assume(xs.Length = 1)
    match xs.Head with
    | Freelancer fee when fee = 1m -> Prove.IsSubsequenceOf(xs, [Salary 1m])
    | _ -> true

[<ProveFails("returns false")>]
let ignoresSalary (incomes: Income list) =
    Prove.Assume(incomes.Length = 1)
    match incomes.Head with
    | Freelancer _ -> true
    | Salary _ -> List.sumBy amount incomes = 0m

type MutablePerson = { mutable Incomes: Income list }

[<Prove>]
let mutableRow (people: MutablePerson list) = people.Length >= 0

[<ProveFails("skipped: mutable list element field")>]
let mutableRowHead (people: MutablePerson list) =
    people.IsEmpty || people.Head.Incomes.Length >= 0

// No bound on either list. Decimal addition can throw before filtering.
[<ProveFails("overflows (decimal arithmetic)")>]
let unrestrictedFilter (people: Person list) =
    eligible people |> List.forall (fun p -> total p <= 10_000m)

[<Prove>]
let severalPeople () =
    let a = { Name = "Ada"; Incomes = [Salary 7_000m; Freelancer 3_000m] }
    let b = { Name = "Ben"; Incomes = [Salary 7_000m; Freelancer 3_000.01m] }
    let c = { Name = "Cem"; Incomes = [] }
    let selected = eligible [a; b; c]
    List.forall (fun p -> total p <= 10_000m) selected
    && List.exists (fun p -> total p = 10_000m) selected
    && List.exists (fun p -> total p = 0m) selected

[<ProveFails("skipped: nested decimal fold needs a safe amount bound")>]
let longIncomes (people: Person list) =
    Prove.Assume(people.Length > 0)
    Prove.Assume(people |> List.forall (fun p -> p.Incomes.Length = 9))
    eligible people |> List.forall (fun p -> total p <= 10_000m)

[<Prove>]
let nullablePeople (people: (Person | null) list) = people.Length >= 0

[<ProveFails("skipped: nullable F# record list elements")>]
let nullablePersonHead (people: (Person | null) list) =
    people.IsEmpty || not (isNull people.Head)

[<Prove>]
let nobody () = List.isEmpty (eligible [])

[<Prove>]
let repeatedPeople () =
    let ada = { Name = "Ada"; Incomes = [Salary 7_000m] }
    let ben = { Name = "Ben"; Incomes = [Salary 12_000m] }
    let cem = { Name = "Cem"; Incomes = [Freelancer 8_000m] }
    let people = [ada; ben; ada; cem]
    Prove.IsFilterOf(people, [ada; ada; cem], fun p -> total p <= 10_000m)

[<ProveFails("returns false")>]
let reversedPeople () =
    let salary = { Name = "Ada"; Incomes = [Salary 7_000m] }
    let fee = { Name = "Ada"; Incomes = [Freelancer 7_000m] }
    let people = [salary; fee]
    Prove.IsFilterOf(people, List.rev (eligible people), fun p -> total p <= 10_000m)

[<ProveFails("returns false")>]
let duplicatedPeople () =
    let ada = { Name = "Ada"; Incomes = [] }
    let cem = { Name = "Cem"; Incomes = [] }
    let people = [ada; cem]
    let selected = eligible people
    Prove.IsFilterOf(people, selected @ selected, fun p -> total p <= 10_000m)

[<ProveFails("overflows (decimal arithmetic)")>]
let exactOverflow (people: Person list) =
    Prove.IsFilterOf(people, eligible people, fun p -> total p <= 10_000m)

let eligibleAt cutoff people =
    List.filter (fun p -> total p <= cutoff) people

[<Prove>]
let raisingCutoff (people: Person list) (lower: decimal) (higher: decimal) =
    Prove.Assume(lower <= higher)
    Prove.Assume(List.forall valid people)
    Prove.IsSubsequenceOf(eligibleAt lower people, eligibleAt higher people)

[<Prove>]
let raisingFromTenThousand (people: Person list) (higher: decimal) =
    Prove.Assume(higher >= 10_000m)
    Prove.Assume(List.forall valid people)
    Prove.IsSubsequenceOf(eligible people, eligibleAt higher people)

[<ProveFails("returns false")>]
let losesOldBoundary (people: Person list) =
    Prove.Assume(List.forall valid people)
    let revised = List.filter (fun p -> total p < 10_000m) people
    Prove.IsSubsequenceOf(eligible people, revised)

[<ProveFails("returns false")>]
let loweringCutoff (people: Person list) =
    Prove.Assume(List.forall valid people)
    Prove.IsSubsequenceOf(eligible people, eligibleAt 9_999m people)

// Different positions can contain structurally equal records. A predicate
// that compares string references can distinguish those positions.
[<Prove>]
let equalNames (a: string) (b: string) =
    Prove.Assume((a = b))
    let people = [{ Name = a; Incomes = [] }; { Name = b; Incomes = [] }]
    let byIdentity name =
        List.filter (fun p -> LanguagePrimitives.PhysicalEquality name p.Name) people
    Prove.IsSubsequenceOf(byIdentity a, byIdentity b)

let raiseSalary = function
    | Salary pay -> Salary (pay + 100m)
    | other -> other

let increaseSalary (p: Person) =
    { p with Incomes = List.map raiseSalary p.Incomes }

[<Prove>]
let salaryIncrease (people: Person list) =
    Prove.Assume(List.forall valid people)
    let updated = people |> List.map increaseSalary
    List.forall2 (fun before after -> total after >= total before) people updated

[<Prove>]
let preservesPeople (people: Person list) =
    Prove.Assume(List.forall valid people)
    let updated = List.map increaseSalary people
    people.Length = updated.Length &&
        List.forall2 (fun before after -> before.Name = after.Name) people updated

[<Prove>]
let staysIneligible (people: Person list) =
    Prove.Assume(List.forall valid people)
    let updated = List.map increaseSalary people
    List.forall2 (fun before after -> total before <= 10_000m || total after > 10_000m) people updated

let deductSalary = function
    | Salary pay -> Salary (pay - 100m)
    | other -> other

[<ProveFails("returns false")>]
let wrongRaise (people: Person list) =
    Prove.Assume(List.forall valid people)
    let updated = people |> List.map (fun p -> { p with Incomes = List.map deductSalary p.Incomes })
    List.forall2 (fun before after -> total after >= total before) people updated

[<ProveFails("overflows (decimal arithmetic)")>]
let unsafeRaise (people: Person list) =
    (List.map increaseSalary people).Length = people.Length

let capSalary = function
    | Salary pay when pay > 10_000m -> Salary 10_000m
    | other -> other

[<Prove>]
let salaryCapTwice (incomes: Income list) =
    let once = List.map capSalary incomes
    List.forall2 (fun a b -> amount a = amount b) once (List.map capSalary once)

[<Prove>]
let mixedRaise () =
    let p = { Name = "Ada"; Incomes = [Salary 9_900m; Freelancer 100m] }
    let q = { Name = "Ben"; Incomes = [] }
    let updated = List.map increaseSalary [p; q]
    total updated.Head = 10_100m &&
        List.forall2 (fun before after -> total after >= total before) [p; q] updated
