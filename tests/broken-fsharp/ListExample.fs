module ListExample

type Income = Freelancer of decimal | Salary of decimal
type Person = { Name: string; Incomes: Income list }

// Keep the record, both union tags and the fractional part in the witness.
[<Prove>]
let underLimit (people: Person list) =
    Prove.Assume(people.Length = 1)
    let p = people.Head
    Prove.Assume(p.Name = "Ada")
    Prove.Assume(p.Incomes.Length = 2)
    Prove.Assume(match p.Incomes.[0] with Salary s -> s = 7000m | _ -> false)
    Prove.Assume(match p.Incomes.[1] with Freelancer fee -> fee = 3000.01m | _ -> false)
    match p.Incomes.[1] with
    | Freelancer fee -> fee <= 3000m
    | Salary _ -> true

[<Prove>]
let sharedNames (people: Person list) =
    Prove.Assume(people.Length = 2)
    let a, b = people.[0], people.[1]
    Prove.Assume(a.Name = "Ada" && a.Incomes.Length = 0 && b.Incomes.Length = 0)
    not (LanguagePrimitives.PhysicalEquality a.Name b.Name)

[<Prove>]
let literalName (people: Person list) =
    Prove.Assume(people.Length = 1 && people.Head.Incomes.Length = 0)
    not (LanguagePrimitives.PhysicalEquality people.Head.Name "Ada")

[<Prove>]
let distinctNames (people: Person list) =
    Prove.Assume(people.Length = 2)
    let a, b = people.[0], people.[1]
    Prove.Assume(a.Name = "Ada" && b.Name = "Ada" && a.Incomes.Length = 0 && b.Incomes.Length = 0)
    LanguagePrimitives.PhysicalEquality a.Name b.Name

[<Prove>]
let sharedArgument (people: Person list) (name: string) =
    Prove.Assume(people.Length = 1 && people.Head.Incomes.Length = 0 && name = "Ada")
    not (LanguagePrimitives.PhysicalEquality people.Head.Name name)
