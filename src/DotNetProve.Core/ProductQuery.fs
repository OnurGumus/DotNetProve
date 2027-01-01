namespace DotNetProve.Core

open System
open System.Collections.Generic
open System.Linq
open System.Text

[<Struct; NoEquality; NoComparison>]
type ProductTerm =
    { Op: string
      Width: int
      Left: string
      Right: string
      Constant: bool }

module private ProductScript =
    let append (buffer: StringBuilder) (text: string) = buffer.Append(text) |> ignore

    // Every signed order at a given width must use the same relation.
    // x > y is y < x, and x >= y is !(x < y).
    let declare (buffer: StringBuilder) (orders: HashSet<int>) (struct (op, width)) =
        let write = append buffer
        let sort = $"(_ BitVec {width})"
        let args = $"((a {sort}) (b {sort}))"
        if ExecutionRules.ComparisonKind op = 2 then
            if orders.Add width then
                write $"(declare-fun less_{width} ({sort} {sort}) Bool)\n"
            let operands = if op = "bvsgt" || op = "bvsle" then "b a" else "a b"
            let less = $"(less_{width} {operands})"
            let test = if op = "bvsge" || op = "bvsle" then $"(not {less})" else less
            write $"(define-fun {op}_of_{width} {args} Bool {test})\n"
        else
            write $"(declare-fun {op}_of_{width} ({sort} {sort}) {sort})\n"
            if op = "bvmul" then
                write $"(define-fun product_{width} {args} {sort}\n"
                write $"  (ite (or (= a (_ bv0 {width})) (= b (_ bv0 {width}))) (_ bv0 {width})\n"
                write $"    (ite (bvule a b) (bvmul_of_{width} a b) (bvmul_of_{width} b a))))\n"

    let bound buffer limit (struct (_, a, x: ProductTerm)) (struct (_, b, y: ProductTerm)) =
        let write = append buffer
        write $"(assert (=> (and (bvule {x.Left} {y.Left}) (bvule {x.Right} {y.Right}) "
        write $"(bvule {y.Left} {limit}) (bvule {y.Right} {limit})) "
        write $"(and (bvsge {a} (_ bv0 {x.Width})) (bvsle {a} {b}))))\n"

// Equal operands give equal results. Products also commute and vanish on
// zero. Real arithmetic is one interpretation, so only unsat carries over.
[<Sealed>]
type ProductQuery() =
    let operators = ResizeArray<struct (int * string * ProductTerm)>()
    let mutable products = 0
    let mutable constantProduct = false
    let mutable hasOrder = false

    static member Check = "(check-sat-using (then simplify propagate-values solve-eqs smt))"
    static member CoarseCheck = "(check-sat-using (then simplify propagate-values solve-eqs (or-else (then ackermannize_bv bit-blast sat) smt)))"
    static member CoarseWork = 32_000_000
    member _.Work = if products = 2 then 5_000_000 else 2_000_000
    member _.HasProducts = products > 0
    member _.HasOrder = hasOrder
    member _.TryCoarse = products >= 2 && not constantProduct

    // Definitions are append-only. Record the operator at emission, never
    // when reusing a shared definition. Strides usually need exact arithmetic.
    member _.Record(offset, name, term: ProductTerm) =
        operators.Add(struct (offset, name, term))
        if term.Op = "bvmul" then
            products <- products + 1
            constantProduct <- constantProduct || term.Constant
        hasOrder <- hasOrder || ExecutionRules.ComparisonKind term.Op = 2

    // Give each arithmetic result its own symbol so simplify can reassemble
    // bytes before solve-eqs substitutes the original expression.
    member _.Materialize(defs: string) =
        let buffer = StringBuilder(defs.Length)
        let mutable start = 0
        let mutable valid = true
        for struct (offset, name, term) in operators do
            match term.Op with
            | "bvmul" | "bvadd" | "bvsub" when valid ->
                let sort = $"(_ BitVec {term.Width})"
                let prefix = $"(define-fun {name} () {sort} ("
                let pos = offset - prefix.Length
                if pos < start || not (defs.AsSpan(pos).StartsWith(prefix.AsSpan(), StringComparison.Ordinal)) then
                    valid <- false
                else
                    let finish = defs.IndexOf('\n', offset)
                    if finish < 0 then valid <- false
                    else
                        buffer.Append(defs, start, pos - start) |> ignore
                        ProductScript.append buffer $"(declare-const {name} {sort})\n(assert (= {name} ("
                        buffer.Append(defs, offset, finish - offset).Append(")\n") |> ignore
                        start <- finish + 1
            | _ -> ()
        if valid then buffer.Append(defs, start, defs.Length - start).ToString() else defs

    member this.Abstract(defs: string) = this.Abstract(defs, false)

    member _.Abstract(defs: string, coarse: bool) =
        let selected = operators.Where(fun struct (_, _, term) -> coarse || term.Op = "bvmul" || term.Op = "bvxor")
        let buffer = StringBuilder(defs.Length)
        let orders = HashSet<int>()
        let symbols = selected.Select(fun struct (_, _, term) -> struct (term.Op, term.Width))
        for symbol in symbols.Distinct().Order() do
            ProductScript.declare buffer orders symbol
        let mutable start = 0
        for struct (offset, _, term) in selected do
            buffer.Append(defs, start, offset - start) |> ignore
            let prefix = if term.Op = "bvmul" then "product_" else term.Op + "_of_"
            buffer.Append(prefix).Append(term.Width) |> ignore
            start <- offset + term.Op.Length
        buffer.Append(defs, start, defs.Length - start) |> ignore
        if not coarse && products = 2 then
            let pair = selected.Where(fun struct (_, _, term) -> term.Op = "bvmul").ToArray()
            let struct (_, _, x) = pair[0]
            let struct (_, _, y) = pair[1]
            let bound = QueryPlan.ProductLimit x.Width y.Width
            if bound > 0UL then
                let limit = $"(_ bv{bound} {x.Width})"
                ProductScript.bound buffer limit pair[0] pair[1]
                ProductScript.bound buffer limit pair[1] pair[0]
        buffer.ToString()
