# 236. Lowest Common Ancestor of a Binary Tree

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/lowest-common-ancestor-of-a-binary-tree/)

If one target is the root and the other is its child, their lowest common ancestor is the root itself.

<!-- paired source -->

[C# solution](../../examples/algorithms/LowestCommonAncestor/Solution.cs) · [C# proof](../../examples/algorithms/LowestCommonAncestor/Proof.cs) · [F# solution](../../examples/algorithms/LowestCommonAncestor/Solution.fs) · [F# proof](../../examples/algorithms/LowestCommonAncestor/Proof.fs) · [Runtime tests](../../examples/algorithms/LowestCommonAncestor/Program.cs)

## What the proof covers

- **Claim** (`FirstContainingSubtree`): The returned object is the lowest subtree root containing both targets, including a target that contains the other.
- **Inputs**: Up to 100,000 nodes of the concrete tree type. Both distinct target objects occur in the tree. Values may repeat.
- **How it checks**: Postorder identifies the first qualifying subtree. The two membership flags refer to object identity.
- **Keep in mind**: Missing targets, identical references and derived node types are excluded.

## How the proof works

[`FirstContainingSubtree`](../topics/binary-trees.md#finding-the-first-match-in-postorder) compares the returned node by identity with the first node in postorder whose subtree contains both targets. All common ancestors lie on one path. Descendants come first, so the first match is the lowest. A target can itself be that match.

`BothTargets` and `PostorderSplit` check the membership bits separately. The public proof checks the stack operations, child lookups, early exit and returned identity. It covers trees of up to 100,000 ordinary `TreeNode` instances with two distinct targets present. Values may repeat. The proof assumes successful allocation and ordinary framework collection behavior.

## Check the example

[Set up DotNetProve](index.md#run-a-proof), then check both languages.

```sh
dotnet prove example LowestCommonAncestor
```

## Try a mistake

Assign both targets the same bit. A subtree containing both can no longer signal that it found the pair.

The edit must refute `FirstContainingSubtree` in both languages at 32 and 64 bits.

```sh
dotnet prove example LowestCommonAncestor --mistake
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
