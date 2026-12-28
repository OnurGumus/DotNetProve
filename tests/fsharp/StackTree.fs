module StackTree

open System.Collections.Generic

[<AllowNullLiteral>]
type Node() =
    [<DefaultValue>] val mutable left: Node
    [<DefaultValue>] val mutable right: Node

let rec private size (p: Node) =
    if isNull p then 0L else 1L + size p.left + size p.right

let rec private most (p: Node) (turns: int) =
    if isNull p then 0
    else max turns (max (most p.left turns) (most p.right (turns + 1)))

// The addition belongs to the child. The accumulator takes a maximum.
let private scan (root: Node) =
    let pending = Stack<Node * int>()
    pending.Push((root, 0))
    let mutable best = 0
    while pending.Count > 0 do
        let p, turns = pending.Pop()
        best <- max best turns
        if not (isNull p.right) then pending.Push((p.right, turns + 1))
        if not (isNull p.left) then pending.Push((p.left, turns))
    best

[<Prove; NoThrow; NoOverflow>]
let MostRightTurns (root: Node) =
    Prove.Assume(Prove.IsTree(root, nameof root.left, nameof root.right))
    let n = size root
    Prove.Assume(n > 0L)
    Prove.Assume(n <= 200000L)
    scan root = most root 0
