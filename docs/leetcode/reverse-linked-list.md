# 206. Reverse Linked List

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · Linked list · [Problem](https://leetcode.com/problems/reverse-linked-list/)

Suppose three nodes hold `4 → 4 → 4`. Printing the values gives the same
line before and after reversal. How can we tell whether any links changed?

[C# solution](../../examples/algorithms/ReverseList/Solution.cs) · [C# proof](../../examples/algorithms/ReverseList/Proof.cs) · [F# solution](../../examples/algorithms/ReverseList/Solution.fs) · [F# proof](../../examples/algorithms/ReverseList/Proof.fs) · [Runtime tests](../../examples/algorithms/ReverseList/Program.cs)

- **Inputs** — Any finite acyclic chain, including null and repeated values.
- **Checked by** `ReversesNodes` — Traversing the result visits exactly the original objects in reverse order and ends at null.
- **Model** — The reference reverses a snapshot of node identities taken before any links change.
- **Limit** — Payload preservation is checked separately at runtime. Cyclic lists are outside the proof.
- **Mutation** — Clear each link instead of pointing it to the previous node. Only the last node survives.

<!-- paired source -->

## Save the suffix first

```csharp
ListNode? prev = null;
while (head != null)
{
    var next = head.next;
    head.next = prev;
    prev = head;
    head = next;
}
return prev;
```

Give the nodes names, `A → B → C`. After the first iteration, `prev` points
to `A → null` and `head` points to `B → C`. Saving `next` before changing
the link keeps the only route to `B`. Each pass moves one node from the
remaining chain to the front of the reversed chain.

## Check the objects in order

```csharp
[Prove, NoThrow]
static bool ReversesNodes(ListNode? head)
{
    Prove.Assume(Prove.Acyclic(head, nameof(ListNode.next)));
    var before = Prove.Nodes(head);
    var result = new Solution().ReverseList(head);
    return Prove.SameNodes(result, before.Reverse());
}
```

`Prove.Nodes` saves the original object references in traversal order.
The snapshot must happen before the call. Afterwards the old head `A` is the
tail, so starting a fresh traversal there would reveal only one node.

`SameNodes` requires exactly `C → B → A → null`. Returning the original head
unchanged or allocating three replacements would fail even with identical values.

The proof covers null and every finite acyclic chain, with unrestricted
integer values. It uses [induction over links](../topics/linked-lists.md#how-the-proof-covers-every-length).
The runtime tests additionally check the payload of each node.

## Run it

```sh
python3 examples/algorithms/check.py ReverseList
python3 examples/algorithms/check.py --fsharp ReverseList
```

```text
ReverseList proved at 32, 64 bits — ReversesNodes
```

[Setup](index.md#run-a-proof) · [See a reversal fail](../topics/linked-lists.md#see-a-reversal-fail)

The edit must refute `ReversesNodes` in both languages at 32 and 64 bits.

```sh
python3 -B examples/algorithms/check-steps.py --only ReverseList
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
