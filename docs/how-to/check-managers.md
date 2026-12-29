# Prevent employees from managing themselves

The code refuses to make an employee their own manager. It still happens, because
a directory can load the same employee twice, and the two records are different
objects.

If both records have the same employee ID, assigning one as the other's manager
must fail. A different ID should succeed. This example assumes that the directory
uses one stable, unique ID per employee.

## Model a missing manager and a rejected assignment

Create a [proof project](index.md#set-up-a-proof-project) named `Specs`
beside your [DotNetProve checkout](../cli.md#run-from-source). Replace
`Class1.cs` or `Library.fs` with the following code.

In C#, a null result means refusal. A returned employee with a null
`Manager` would mean the update removed the manager. F# uses `Error` for
refusal and `Ok` with `Manager = None` for the second case.

```csharp
static class Employees
{
    sealed record Employee(int Id, Employee? Manager);

    static Employee? assign(Employee employee, Employee manager)
    {
        if (ReferenceEquals(employee, manager)) return null;
        return new Employee(employee.Id, manager);
    }

    [Prove]
    static bool assignmentPolicy(Employee employee, Employee manager)
    {
        var updated = assign(employee, manager);
        if (updated is null) return employee.Id == manager.Id;
        return updated.Manager is { } m && updated.Id == employee.Id
            && m.Id == manager.Id && m.Id != updated.Id;
    }
}
```

<div class="fs-alt"></div>

```fsharp
module Employees

type Employee = { Id: int; Manager: Employee option }

let assign (employee: Employee) (manager: Employee) =
    if obj.ReferenceEquals(employee, manager) then Error "self"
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
```

The spec `assignmentPolicy` goes through what `assign` can return:

- **Refusal** is right only when the two IDs are equal.
- **An update without a manager** is always wrong.
- **An update with a manager** is right when the employee kept their ID, the manager is
  the requested one, and the two IDs differ.

## Find the duplicate employee

Run these commands from `Specs` with Z3, the solver DotNetProve uses, on your
path. They use the local prover. With
[DotNetProve 0.1.7 or newer](../cli.md#install-as-a-net-tool)
installed, you can replace `dotnet run -c Release --project ../DotNetProve/src/DotNetProve --`
with `dotnet prove`.

```sh
dotnet build -c Release
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only assignmentPolicy
```

The check fails with `returns false` and exit code 1. The prover considers both
arguments pointing to one object and the two arguments pointing to distinct
objects. Here is one failing input in F#. C# prints `null` for a missing manager.

```text
employee = { Id = 0, Manager = None }
manager  = { Id = 0, Manager = None }
```

The records have identical fields but occupy different objects. Follow them
through the code:

1. `obj.ReferenceEquals` asks whether both arguments are the same object. It
   returns `false`, so `assign` accepts the manager.
2. In `assignmentPolicy`, the check `m.Id <> updated.Id` becomes `0 <> 0`
   and fails.

Comparing whole records with `=` wouldn't fix this. It would still miss copies
with different manager histories.

## Compare employee IDs

```diff
-        if (ReferenceEquals(employee, manager)) return null;
+        if (employee.Id == manager.Id) return null;
```

<div class="fs-alt"></div>

```diff
-    if obj.ReferenceEquals(employee, manager) then Error "self"
+    if employee.Id = manager.Id then Error "self"
```

Rebuild and repeat the same check. Expect `assignmentPolicy` to report
`proved`. Both records above have ID 0, so `assign` now refuses the assignment, which is
the right answer for equal IDs.

The spec also stops the fix from going too far. The refusal branch rules out
rejecting everyone. The success branch checks that the employee keeps their ID and
receives a manager with the requested, different ID.

Adding `Prove.Assume(employee.Id <> manager.Id)` to the spec would exclude the
case this rule needs to catch. The original code would then pass.

## Apply the rule to your directory

The ideas below are independent. Pick the ones that match your code. The
[manager tests](../../tests/fsharp/Manager.fs) have an example of most of them.

### Store the decision

If the directory stores an assignment decision, a field of type
`Result<Employee, string>` can hold the updated employee or the refusal
reason. Match on the field before reading the payload, the value inside `Ok` or
`Error`.

### Make the caller responsible

Add this example inside `Employees`. In F#, open `System.Diagnostics.Contracts`.
`setManager` demands different IDs, and `badAssignment` breaks that demand.

```csharp
    static Employee setManager(Employee employee, Employee manager)
    {
        System.Diagnostics.Contracts.Contract.Requires(employee.Id != manager.Id);
        return new Employee(employee.Id, manager);
    }

    [ProveFails("breaks the Requires")]
    static Employee badAssignment(Employee e) => setManager(e, e);
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/fsharp/Manager.fs"
let setManager (employee: Employee) (manager: Employee) =
    Contract.Requires(employee.Id <> manager.Id)
    { employee with Manager = Some manager }

[<ProveFails("breaks the Requires")>]
let badAssignment (e: Employee) = setManager e e
```

`ProveFails` marks a spec that is expected to fail.

In the F# tests, `selfReference` shows how to recognize a counterexample where a
record is its own manager. The report says `e = { Id = 0, Manager = Some e }`. The
name `e` inside the record means that `Manager` points back to the employee `e`.

### Enforce the rule on every employee

To enforce the rule whenever an employee is created, make the record
representation private. The `Staff` example in the same test file declares
an [object invariant](../topics/type-contracts.md#object-invariants), a condition
that must hold for every `Staff` value. It checks a factory that requires different
IDs and catches a second factory that omits the requirement. A public record would
let callers bypass both factories.

## What this check leaves open

This check covers one direct assignment. It leaves these unchecked:

- Existing data.
- Longer cycles, such as Alice reporting to Bob while Bob reports to Alice.

To check a fixed number of links, match each successive
`Manager` and handle `None` at every step. For five distinct managers
above one employee, pass [`--object-limit 5`](../reference/objects.md#following-object-references).
The default allows four additional employees. See the
[F# payload limits](../reference/fsharp-lists.md).
