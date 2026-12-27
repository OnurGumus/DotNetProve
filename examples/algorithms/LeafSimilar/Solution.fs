namespace LeetCode.LeafSimilar

open System
open System.Collections.Generic

[<AllowNullLiteral>]
type TreeNode =
    val mutable ``val``: int
    val mutable left: TreeNode
    val mutable right: TreeNode
    new(value, left, right) = { ``val`` = value; left = left; right = right }
    new(value, left) = TreeNode(value, left, null)
    new(value) = TreeNode(value, null, null)

/// LeetCode 872. Ignore internal nodes and compare the leaves in traversal order.
type Solution() =
    /// Equal sequences agree at every position and have equal lengths.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Same(a: int[], b: int[]) =
        if a.Length <> b.Length then false
        else
            let mutable i = 0
            while i < a.Length && a[i] = b[i] do
#if PROOF
                Prove.Invariant(0 <= i && i <= a.Length)
                Prove.Invariant(System.Diagnostics.Contracts.Contract.ForAll(0, i, fun k -> a[k] = b[k]))
                Prove.Decreases(int64 (a.Length - i))
#endif
                i <- i + 1
            i = a.Length

    /// The left child goes on top so its whole subtree is visited first.
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member internal Leaves(root: TreeNode) =
        let output = ResizeArray<int>()
        let work = Stack<TreeNode>()
        if not (obj.ReferenceEquals(root, null)) then work.Push(root)
        while work.Count > 0 do
            let node = work.Pop()
            if obj.ReferenceEquals(node.left, null) && obj.ReferenceEquals(node.right, null) then
                output.Add node.``val``
            if not (obj.ReferenceEquals(node.right, null)) then work.Push(node.right)
            if not (obj.ReferenceEquals(node.left, null)) then work.Push(node.left)
        output.ToArray()

    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    member _.LeafSimilar(root1: TreeNode, root2: TreeNode) =
        Solution.Same(Solution.Leaves(root1), Solution.Leaves(root2))
