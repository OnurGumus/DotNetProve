module Bindings

open Frames
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

// Both inputs can name the same ledger. The binding stays put through all
// branches, while each update through an alias must be visible immediately.
[<Prove>]
let branchAliases (left: Ledger) (right: Ledger) pickLeft (flags: int) =
    let selected = if pickLeft then left else right
    let alias = selected
    let before = selected.Posted
    if flags &&& 1 <> 0 then alias.Posted <- alias.Posted + 1
    if flags &&& 2 <> 0 then selected.Posted <- selected.Posted + 2
    if flags &&& 4 <> 0 then alias.Posted <- alias.Posted + 4
    if flags &&& 8 <> 0 then selected.Posted <- selected.Posted + 8
    obj.ReferenceEquals(alias, selected) && alias.Posted = before + (flags &&& 15)

[<ProveFails("returns false")>]
let overlappingInputs (left: Ledger) (right: Ledger) =
    let before = left.Posted
    right.Posted <- before + 1
    left.Posted = before

[<Prove>]
let perIteration (left: Ledger) (right: Ledger) n =
    Prove.Assume(n >= 0)
    let mutable i = 0
    while i < n do
        Prove.Invariant(0 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        let selected = if i % 2 = 0 then left else right
        let alias = selected
        selected.Posted <- i
        if i > 0 then Contract.Assert(alias.Posted = i)
        i <- i + 1
    i = n

[<ProveFails("fails a Contract.Assert")>]
let perIterationBug (left: Ledger) (right: Ledger) =
    let n = 2
    let mutable i = 0
    while i < n do
        Prove.Invariant(0 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        let selected = if i % 2 = 0 then left else right
        selected.Posted <- i
        if i > 0 then Contract.Assert(selected.Posted = 0)
        i <- i + 1
    i = n

[<ProveFails("skipped: an annotated loop changing a non-numeric local")>]
let loopCarried (left: Ledger) (right: Ledger) n =
    Prove.Assume(n >= 0)
    let mutable selected = left
    let mutable i = 0
    while i < n do
        Prove.Invariant(0 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        if i = 1 then selected <- right
        i <- i + 1
    obj.ReferenceEquals(selected, left)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let read (f: unit -> int) = f()

[<Prove>]
let captureAlias (left: Ledger) (right: Ledger) pickLeft =
    let selected = if pickLeft then left else right
    let get = fun () -> selected.Posted
    selected.Posted <- 7
    read get = 7

[<ProveFails("returns false")>]
let captureCell (replace: bool) =
    let mutable value = 1
    let get = fun () -> value
    if replace then value <- 7
    read get = 1

[<Prove>]
let captureReference (left: Ledger) (right: Ledger) replace =
    let mutable selected = left
    let get = fun () -> selected.Posted
    if replace then selected <- right
    selected.Posted <- 7
    read get = 7

[<ProveFails("returns false")>]
let staleCapture replace =
    let mutable selected = { Posted = 1 }
    let get = fun () -> selected.Posted
    if replace then selected <- { Posted = 7 }
    read get = 1

[<Prove>]
let writeInClosure (replace: bool) =
    let mutable value = 1
    let update () =
        if replace then value <- 7
        value
    let result = read update
    result = value && value = (if replace then 7 else 1)

[<NoAlloc; ProveFails("allocates: new Microsoft.FSharp.Core.FSharpRef")>]
let cellAllocates () =
    let mutable value = 1
    read (fun () -> value <- value + 1; value)

// Queue<Ledger> and Queue<Ledger | null> have the same IL call signatures.
type Pending() =
    let waiting = System.Collections.Generic.Queue<Ledger | null>()

    [<Prove>]
    member _.EnqueueMissing() = task { waiting.Enqueue(null) }

    [<ProveFails("returns false")>]
    member _.AssumePresent() = task {
        let alias = waiting
        let next = alias.Dequeue()
        return not (isNull next)
    }
