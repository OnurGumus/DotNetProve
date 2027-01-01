open DotNetProve.Quotations
open System
open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.Patterns

let check name expected result =
    printfn "%s  %A" name result
    if not (expected result) then failwithf "%s failed" name

let unsupported = function Unsupported _ -> true | _ -> false
let overflow = function
    | Counterexample [input] -> input.StartsWith("x = 2147483647 ")
    | _ -> false

prove <@ fun (x: int) -> x + 1 > x @> |> check "increment" overflow
if Int32.MaxValue + 1 > Int32.MaxValue then failwith "Witness did not reproduce"
prove <@ fun x -> x = Int32.MaxValue || x + 1 > x @> |> check "guard" ((=) Proved)

let positive = <@ fun x -> x > 0 @>
prove <@ fun x y -> not ((%positive) x && (%positive) y) || x + y > 0 @>
|> check "spliced predicate" (function
    | Counterexample [a; b] ->
        let number (s: string) = int (s.Split(' ')[2])
        let x, y = number a, number b
        a.StartsWith("x = ") && b.StartsWith("y = ") && x > 0 && y > 0 && x + y <= 0
    | _ -> false)

prove <@ fun (flag: bool) (x: int) ->
    let y = if flag then x * 2 else -x
    let x = y - 1
    (x + 1 = y) && (flag <> not flag) @>
|> check "branches and shadowing" ((=) Proved)
prove <@ fun (x: int) y -> (x < y) = (y >= x && x <> y) && (x <= y) = not (x > y) @>
|> check "signed comparisons" ((=) Proved)

let smaller = <@ fun (x: int) y -> if x < y then x else y @>
proveWithBudget 30000 <@ fun x y -> let z = (%smaller) y x in z <= x && z <= y @>
|> check "curried splice" ((=) Proved)
try
    proveWithBudget 0 <@ fun x -> x + 1 > x @> |> ignore
    failwith "Accepted a zero budget"
with :? ArgumentException as ex when ex.ParamName = "budgetMs" -> ()
prove <@ fun (x: int) -> let mutable copy = x in copy = x @> |> check "mutation" unsupported
prove <@ fun (x: int) -> DateTime.Now.Day = x @> |> check "property read" unsupported
prove <@ fun x -> Checked.(+) x 1 > x @> |> check "checked arithmetic" unsupported
prove <@ fun x -> x / 2 < x @> |> check "division" unsupported
prove <@ fun (x: int64) -> x = x @> |> check "other input types" unsupported
prove <@ fun x -> x + 1 @> |> check "non-Boolean result" unsupported
let mutable called = false
let sideEffect x = called <- true; x
prove <@ fun (x: int) -> sideEffect x = x @> |> check "user call" unsupported
if called then failwith "Ran quoted code"

// A custom witness can change the meaning of an otherwise familiar call.
match <@ 1 + 2 @> with
| CallWithWitnesses(None, add, impl, _, args) ->
    let body = Expr.CallWithWitnesses(add, impl, [ <@ fun (x: int) (y: int) -> x - y @> ], args)
    prove <@ fun (x: int) -> x = %(Expr.Cast<int> body) @> |> check "custom witness" unsupported
| _ -> failwith "Expected an addition with a witness"

// Call also matches CallWithWitnesses. Preserve the usual forwarding
// lambda's shape, but give the dynamic call different arithmetic.
match <@ 1 + 2 @> with
| CallWithWitnesses(None, add, impl, [Lambda(a, Lambda(b, Call(None, target, operands)))], args) ->
    let subtract = <@ fun (x: int) (y: int) -> x - y @>
    let inner = Expr.CallWithWitnesses(target, impl, [subtract], operands)
    let forward = Expr.Lambda(a, Expr.Lambda(b, inner))
    let body = Expr.CallWithWitnesses(add, impl, [forward], args) |> Expr.Cast<int>
    prove <@ fun (x: int) -> x + %body = x + 3 @> |> check "nested binary witness" unsupported
| _ -> failwith "Expected an addition with a forwarding lambda"

match <@ fun (x: int) -> -x @> with
| Lambda(x, CallWithWitnesses(None, neg, impl, [Lambda(a, Call(None, target, operands))], args)) ->
    let inner = Expr.CallWithWitnesses(target, impl, [ <@ fun (n: int) -> n @> ], operands)
    let body = Expr.CallWithWitnesses(neg, impl, [Expr.Lambda(a, inner)], args)
    let identity = Expr.Lambda(x, body) |> Expr.Cast<int -> int>
    prove <@ fun x -> (%identity) x = -x @> |> check "nested unary witness" unsupported
| _ -> failwith "Expected negation with a forwarding lambda"

let solver = Environment.GetEnvironmentVariable "Z3"
try
    Environment.SetEnvironmentVariable("Z3", IO.Path.Combine(__SOURCE_DIRECTORY__, "missing-z3"))
    prove <@ fun x -> x + 1 > x @>
    |> check "missing solver" (function Unresolved _ -> true | _ -> false)
finally
    Environment.SetEnvironmentVariable("Z3", solver)
