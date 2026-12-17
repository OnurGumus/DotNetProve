# Prevent employees from managing themselves

A directory can load the same employee twice. If both records have the
same employee ID, assigning one as the other's manager must fail. A
different ID should succeed. This example assumes that the directory
uses one stable, unique ID per employee.

## Model a missing manager and a rejected assignment

Create an [F# proof project](index.md#set-up-a-proof-project) named `Specs`
beside your [DotNetProve checkout](../cli.md#run-from-source). Replace
`Specs/Library.fs` with the following code.

`None` means the employee has no manager. `Error` means the attempted
assignment failed. Keeping those cases separate lets the proof distinguish
a refusal from an update that silently removes the manager.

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

## Find the duplicate employee

Run these commands from `Specs` with Z3 on your path. They use the local
prover. With [DotNetProve 0.1.7 or newer](../cli.md#install-as-a-net-tool)
installed, you can replace `dotnet run -c Release --project ../DotNetProve/src/DotNetProve --`
with `dotnet prove`.

```sh
dotnet build -c Release
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only assignmentPolicy
```

The prover considers both arguments pointing to one object and the two
arguments pointing to distinct objects. Here is one failing input.

```text
employee = { Id = 0, Manager = None }
manager  = { Id = 0, Manager = None }
```

The records have identical fields but occupy different objects.
`obj.ReferenceEquals` returns `false`, so `assign` accepts the manager.
In `assignmentPolicy`, the check `m.Id <> updated.Id` becomes `0 <> 0`
and fails. Comparing whole records would still miss copies with different
manager histories.

## Compare employee IDs

```diff
-    if obj.ReferenceEquals(employee, manager) then Error "self"
+    if employee.Id = manager.Id then Error "self"
```

Rebuild and repeat the same check. Expect `assignmentPolicy` to report
`proved`. The `Error` branch rules out rejecting everyone. The `Ok` branch
checks that the employee keeps their ID and receives a manager with the
requested, different ID. Adding `Prove.Assume(employee.Id <> manager.Id)`
would exclude the case this rule needs to catch.

## Apply the rule to your directory

If the directory stores an assignment decision, a field of type
`Result<Employee, string>` can hold the updated employee or the refusal
reason. Match on the field before reading the payload. The
[manager tests](../../tests/fsharp/Manager.fs) also show how to check
a caller against `Contract.Requires` and how to recognize a counterexample
where `Manager = Some e` points back to the employee `e`.

To enforce the rule whenever an employee is created, make the record
representation private. The `Staff` example in the same test file declares
an [object invariant](../specs.md#object-invariants). It checks a factory
that requires different IDs and catches a second factory that omits the
requirement. A public record would let callers bypass both factories.

This check covers one direct assignment. It leaves existing data and
longer cycles, such as Alice reporting to Bob while Bob reports to Alice,
unchecked. To check a fixed number of links, match each successive
`Manager` and handle `None` at every step. For five distinct managers
above one employee, pass [`--object-limit 5`](../support.md#following-object-references).
The default allows four additional employees. See the
[F# payload limits](../support.md#f-lists-options-and-results).
