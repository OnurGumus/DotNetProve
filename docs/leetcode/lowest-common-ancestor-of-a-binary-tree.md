# 236. Lowest Common Ancestor of a Binary Tree

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/lowest-common-ancestor-of-a-binary-tree/)

If one target is the root and the other is its child, their lowest common ancestor is the root itself.

[C# solution](../../examples/algorithms/LowestCommonAncestor/Solution.cs) · [C# proof](../../examples/algorithms/LowestCommonAncestor/Proof.cs) · [F# solution](../../examples/algorithms/LowestCommonAncestor/Solution.fs) · [F# proof](../../examples/algorithms/LowestCommonAncestor/Proof.fs) · [Runtime tests](../../examples/algorithms/LowestCommonAncestor/Program.cs)

- **Inputs** — Up to 100,000 nodes of the concrete tree type. Both distinct target objects occur in the tree. Values may repeat.
- **Checked by** `FirstContainingSubtree` — The returned object is the lowest subtree root containing both targets, including a target that contains the other.
- **Model** — Postorder identifies the first qualifying subtree. The two membership flags refer to object identity.
- **Limit** — Missing targets, identical references and derived node types are excluded.
- **Mutation** — Assign both targets the same bit. A subtree containing both can no longer signal that it found the pair.

<!-- paired source -->

## How the proof works

[`FirstContainingSubtree`](../topics/binary-trees.md#finding-the-first-match-in-postorder) compares the returned node by identity with the first node in postorder whose subtree contains both targets. All common ancestors lie on one path. Descendants come first, so the first match is the lowest. A target can itself be that match.

`BothTargets` and `PostorderSplit` check the membership bits separately. The public proof checks the stack operations, child lookups, early exit and returned identity. It covers trees of up to 100,000 ordinary `TreeNode` instances with two distinct targets present. Values may repeat. The proof assumes successful allocation and ordinary framework collection behavior.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `FirstContainingSubtree` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py LowestCommonAncestor
python3 examples/algorithms/check.py --fsharp LowestCommonAncestor
python3 -B examples/algorithms/check-steps.py --only LowestCommonAncestor
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
