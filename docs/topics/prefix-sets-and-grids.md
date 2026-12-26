# Prove prefix set and grid algorithms

This page covers two well-known data structure problems, each with its own
ready-made check:

- **[Prefix sets](#prefix-sets).** You store words in a tree of characters,
  called a trie. Does it find exactly the words you inserted, and every prefix of
  them, after any series of calls?
- **[Connected components](#counting-connected-components).** You count the
  islands in a grid of `'0'` and `'1'` cells. Does your search count each island
  exactly once?

In both cases your implementation stays as it is. The spec is a separate C#
method that uses markers, which are calls that only the prover understands. Copy
the matching [C# annotations](../../annotations/Prove.cs) into the build you
check, and use an optimized build. The markers throw if they run, so don't call
the specs yourself.

The specs below carry two more attributes. `[NoThrow]` checks that no
[exception can escape](exceptions.md#checking-for-exceptions), and `[NoOverflow]`
checks for [integer overflow](integer-overflow.md).

## Prefix sets

A trie stores each word as a path. Words that start the same way share the start
of the path. After you insert `"app"` and `"apple"`, there is one path:

```text
root → a → p → p* → l → e*
```

The `*` marks a node where a stored word ends. This one is from the
[Trie example](../../examples/algorithms/Trie/Trie.cs):

```csharp
    private sealed class Node
    {
        public readonly Node?[] Children = new Node?[26];
        public bool IsWord;
    }

    private readonly Node root = new();

    public void Insert(string word)
    {
        var node = root;
        foreach (char c in word)
            node = node.Children[c - 'a'] ??= new Node();
        node.IsWord = true;
    }

    public bool Search(string word) => Find(word)?.IsWord == true;

    public bool StartsWith(string prefix) => Find(prefix) != null;

    private Node? Find(string text)
    {
        var node = root;
        foreach (char c in text)
        {
            node = node.Children[c - 'a'];
            if (node == null)
                return null;
        }
        return node;
    }
```

The spec has no parameters and makes a single call to `Prove.PrefixSet`. It
compares the class with an ordinary set of strings:

```csharp
[Prove, NoThrow, NoOverflow]
static void PrefixTree() => Prove.PrefixSet<Trie>(
    nameof(Trie.Insert), nameof(Trie.Search), nameof(Trie.StartsWith),
    'a', 'z', 2000);
```

| Argument | Meaning |
| --- | --- |
| `Trie` | The class to check. |
| `nameof(Trie.Insert)` | The method that adds a word to the set. |
| `nameof(Trie.Search)` | The method that says whether a word is in the set. |
| `nameof(Trie.StartsWith)` | The method that says whether **any** stored word starts with the argument. |
| `'a', 'z'` | The first and last allowed character, inclusive. |
| `2000` | The maximum length of a word or prefix. |

### Run the check

Get Z3 and the source as described in [Run from source](../cli.md#run-from-source).
Then run these commands from the repository root:

```sh
dotnet build examples/algorithms/Trie -c Proof
dotnet run -c Release --project src/DotNetProve -- \
  examples/algorithms/Trie/bin/Proof/net10.0/Trie.dll --only PrefixTree
```

`-c Proof` selects the optimized configuration of these example projects that
includes the specs. `--only` picks one spec by name. Look for this line, with a
different time:

```text
ok   PrefixTree (nint 64): proved [158 ms]
```

### What the check covers

The check starts with a new instance. It covers every finite series of calls to
the three named methods, made one after another. Every argument is a string that:

- isn't null
- has a length from one through the maximum you gave
- contains only UTF-16 code units (`char` values) between the two character
  bounds, inclusive

Strings are equal when their characters are the same (ordinal comparison).

For example, after you insert `"apple"`, `Search("app")` must return false and
`StartsWith("app")` must return true. If you then insert `"app"`, both must
return true, and `"apple"` must still be there.

Three mistakes this finds, from the [trie tests](../../tests/csharp/Trie.cs):

- A search that checks only whether the path exists fails on the first query
  above. It says that `"app"` is a stored word.
- Replacing an existing child with a new node loses the longer word.
- A character range that is wider than the child array reads outside it.

The first of these reports:

```text
prefix set: WrongExact gives the wrong answer for a proper prefix that was never inserted
```

A proper prefix is one that is shorter than the word itself. `WrongExact` is the
name of the faulty search.

### How the prover checks a prefix set

You can skip this section if you only want to write specs.

The prover reads the two constructors, for the class and for its nodes, and the
compiled loops over the strings. It then uses **induction**: it shows that the
trie is right at the start, and that no single insertion can make it wrong.

"Right" means two properties, for an arbitrary nonempty string called the probe:

- a path for the probe exists exactly when the probe is a prefix of a stored word
- the last node on that path is marked as a word exactly when the probe is in the
  set

An empty root establishes both. For an insertion, the prover follows the change
to one child slot, both when the slot is empty and when it is already occupied.
It uses the same tracking of fields and aliases as for
[linked lists](linked-lists.md) and [binary trees](binary-trees.md). An alias is a
second reference to the same object. The prover records whether each node is new
or shared with the old tree.

Z3 checks the child indexes, that the loop moves forward, and the two properties
after a step. For what remains of the string, which is shorter, the prover can use
the induction assumption.

The prover evaluates the query code in three situations: a missing path, an
inserted word and, when possible, a proper prefix. Queries must leave the tree
unchanged, so the two properties hold across calls.

See the [compiled forms](../reference/arrays-and-spans.md#array-backed-prefix-sets)
the prover accepts and the [positive and negative tests](../../tests/csharp/Trie.cs).

## Counting connected components

In this grid, `'1'` is land and `'0'` is water:

```text
1 1 0
0 0 0
0 0 1
```

There are two islands. Cells belong to the same island when you can get from one
to the other by horizontal or vertical steps over land. Such a group is called a
**connected component**.

A flood fill counts them. It scans the grid, and when it finds land it hasn't
visited, it adds one to the count and visits the whole island. The
[grid example](../../tests/csharp/GridComponents.cs) does this with an ordinary
queue and a table of visited cells:

```csharp
    static int CountRegions(char[][] grid)
    {
        int rows = grid.Length, cols = grid[0].Length;
        var visited = new bool[rows, cols];
        var queue = new Queue<(int, int)>();
        var directions = new[] { (-1, 0), (1, 0), (0, -1), (0, 1) };
        int count = 0;

        for (int r = 0; r < rows; r++)
        {
            for (int c = 0; c < cols; c++)
            {
                if (grid[r][c] != '1' || visited[r, c])
                    continue;

                count++;
                visited[r, c] = true;
                queue.Enqueue((r, c));

                while (queue.Count > 0)
                {
                    var (x, y) = queue.Dequeue();
                    foreach (var (dr, dc) in directions)
                    {
                        int nr = x + dr, nc = y + dc;
                        if (nr >= 0 && nr < rows && nc >= 0 && nc < cols &&
                            grid[nr][nc] == '1' && !visited[nr, nc])
                        {
                            visited[nr, nc] = true;
                            queue.Enqueue((nr, nc));
                        }
                    }
                }
            }
        }
        return count;
    }
```

The spec says which grids are allowed and what the count must be:

```csharp
[Prove, NoThrow, NoOverflow]
static bool CountsComponents(char[][] grid)
{
    Prove.Assume(Prove.BinaryGrid(grid, 300, 300));
    var land = Prove.Cells(grid, '1');
    int expected = Prove.ComponentCount(land, Adjacency.Orthogonal);
    return CountRegions(grid) == expected;
}
```

`Prove.BinaryGrid(grid, 300, 300)` requires all of these:

- The grid and its rows aren't null.
- All rows have the same length.
- The number of rows and the number of columns are both between one and the limits
  you give, here 300.
- Every cell is `'0'` or `'1'`.

Rows may share storage, meaning two rows can be the same array.

`Prove.Cells` selects positions by value. Choose `'1'` for land or `'0'` for
water. Then `Prove.ComponentCount` counts groups using the neighbours you
allow. Consider the two land cells here.

```text
10
01
```

| Adjacency | Allowed steps | Land groups |
| --- | --- | --- |
| `Adjacency.Orthogonal` | Up, down, left, right | 2 |
| `Adjacency.EightWay` | Those four steps plus the four diagonals | 1 |

The example uses the first rule. To check the second, include all four
diagonal offsets in the traversal and use `Adjacency.EightWay` in the spec.
Existing calls to `Prove.Components4(grid, '1')` use the first rule.

### How the prover checks the count

You can skip this section unless a proof is left open.

The prover reads these parts from the compiled method: the order of the scan, the
operations on the queue, the coordinate offsets, the conditions and the counter
updates. The queue is called the **worklist** below, because it holds the cells
still to be processed. The argument applies to the
[supported traversals](../reference/arrays-and-spans.md#binary-grid-traversals) and
has four steps:

1. **A search starts at the right cells.** For an arbitrary cell, the search
   starts exactly when that cell has the selected value and has not been visited.
   Each new cell is marked before it enters the worklist.
2. **A search visits one whole component.** Take an arbitrary pair of matching
   neighbours. Once one has been processed, the other has been marked. Each
   newly found cell stays in the starting component. Suppose the worklist is empty
   and a cell was missed. A path to that cell would have a first step from a
   visited cell to a missed one, and that contradicts the rule about neighbours.
3. **A search ends.** Add the number of unmarked cells to the number of waiting
   cells. Each removal from the worklist makes this total smaller. Finding a new
   cell keeps it the same, because an unmarked cell becomes a waiting one. The
   worklist therefore empties, even if the grid contains loops of land.
4. **The count is right.** At each position of the scan, the counter plus the
   number of components still unvisited equals the initial count. The complete
   scan leaves none unvisited. The spec checks the actual return expression.

The prover checks the compiled control flow and compares the offsets with the
selected adjacency. Z3 checks
the conditions that result, including the bounds checks, the rule about
neighbours, progress and the counter arithmetic.

### If the check doesn't pass

- **Skipped.** Missing or extra directions leave the claim unresolved. If a
  step of the induction fails, the message starts with `grid induction`.
- **Failed.** A wrong return value can fail the spec even when the traversal
  itself is correct, for example `CountRegions(grid) + 1`.
