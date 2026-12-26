namespace LeetCode.TreeRemove

/// A binary search tree uses strict ordering, so each key occurs at most once.
[<AllowNullLiteral>]
type TreeNode =
    val mutable ``val``: int
    val mutable left: TreeNode
    val mutable right: TreeNode
    new(value, left, right) = { ``val`` = value; left = left; right = right }
    new(value, left) = TreeNode(value, left, null)
    new(value) = TreeNode(value, null, null)

type Solution() =
    /// Descend on the only side that can contain the key. With two children,
    /// move the smallest key of the right subtree up and delete its old occurrence.
    member this.DeleteNode(root: TreeNode, key: int) : TreeNode =
        if obj.ReferenceEquals(root, null) then null
        elif key < root.``val`` then
            root.left <- this.DeleteNode(root.left, key)
            root
        elif key > root.``val`` then
            root.right <- this.DeleteNode(root.right, key)
            root
        elif obj.ReferenceEquals(root.left, null) then root.right
        elif obj.ReferenceEquals(root.right, null) then root.left
        else
            let mutable successor = root.right
            while not (obj.ReferenceEquals(successor.left, null)) do
                successor <- successor.left
            root.``val`` <- successor.``val``
            root.right <- this.DeleteNode(root.right, successor.``val``)
            root
