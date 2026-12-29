# 208. Implement Trie

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · Trie · [Problem](https://leetcode.com/problems/implement-trie-prefix-tree/)

After inserting `"carpet"`, what should `Search("car")` return? A trie stores
a shared path for every prefix, but only some paths end at a complete word.

[C# solution](../../examples/algorithms/Trie/Trie.cs) · [C# proof](../../examples/algorithms/Trie/Proof.cs) · [F# solution](../../examples/algorithms/Trie/Solution.fs) · [F# proof](../../examples/algorithms/Trie/Proof.fs) · [Runtime tests](../../examples/algorithms/Trie/Program.cs)

- **Inputs** — Any finite sequential history on a fresh trie. Each argument contains 1–2,000 lowercase English letters. This includes histories beyond 30,000 calls.
- **Checked by** `PrefixTree` — Insertion, exact lookup and prefix lookup agree with a set of inserted words, even after duplicate inserts.
- **Model** — A word must end at a marked node. A prefix needs only a path in the trie.
- **Limit** — Allocation must succeed. Concurrent calls and empty arguments are outside the model.
- **Mutation** — Leave the final node unmarked. Even a word just inserted cannot be found by exact search.

<!-- paired source -->

## Distinguish a word from a path

```csharp
public bool Search(string word) => Find(word)?.IsWord == true;
public bool StartsWith(string prefix) => Find(prefix) != null;
```

`Find` follows one edge per letter and returns null if an edge is missing.
The final node's `IsWord` flag records whether insertion ended there.

| Call | Answer | Reason |
| --- | --- | --- |
| `Insert("carpet")` | — | Creates a path with a flag at the final t. |
| `Search("car")` | false | The r has no flag yet. |
| `StartsWith("car")` | true | The path already exists. |
| `Insert("car")` | — | Sets the flag at r and keeps its children. |
| `Search("carpet")` | true | The longer path still ends at a flagged node. |

## Check any sequence of operations

```csharp
[Prove, NoThrow, NoOverflow]
static void PrefixTree() => Prove.PrefixSet<Trie>(
    nameof(Trie.Insert), nameof(Trie.Search), nameof(Trie.StartsWith), 'a', 'z', 2000);
```

`PrefixTree` tells DotNetProve which operations to compare with a set of
inserted words. Exact search checks membership. A prefix query asks whether
at least one member begins with the argument. Repeated insertion must leave
both answers unchanged.

The check starts with a fresh instance and covers every finite sequence of
sequential calls. Arguments contain 1 through 2,000 lowercase English letters.
The final number limits each argument's length. The history itself has no
fixed call limit. The proof assumes successful allocation.

## Run it

```sh
python3 examples/algorithms/check.py Trie
python3 examples/algorithms/check.py --fsharp Trie
```

```text
Passed 30000 calls against a set of 4807 distinct words.
Trie proved at 32, 64 bits — PrefixTree
```

The first line describes one runtime experiment. The second covers all
histories in the model.

[Setup](index.md#run-a-proof) · [How the trie proof works](../topics/prefix-sets-and-grids.md#how-the-prover-checks-a-prefix-set)

The edit must refute `PrefixTree` in both languages at 32 and 64 bits.

```sh
python3 -B examples/algorithms/check-steps.py --only Trie
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
