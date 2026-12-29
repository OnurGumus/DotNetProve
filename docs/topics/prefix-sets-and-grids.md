# Prove prefix set, grid and graph algorithms

Choose a property to check in an optimized build.

- **[Prefix sets](#prefix-sets).** You store words in a tree of characters,
  called a trie. Does it find exactly the words you inserted, and every prefix of
  them, after any series of calls?
- **[Connected components](#counting-connected-components).** You count the
  islands in a grid of `'0'` and `'1'` cells. Does your search count each island
  exactly once?
- **[Graphs](#searching-a-graph).** Does a search find everyone reachable from
  one vertex or count every connected component?
- **[Tree edges](#counting-edges-in-a-rooted-tree).** Which edges point
  away from the root?
- **[Grid distances](#shortest-distances-on-a-grid).** How far is each target
  from its nearest starting point?

Write the spec in a separate method. Its markers are calls that only the
prover understands. Copy the [C# annotations](../../annotations/Prove.cs)
into the proof build. The [F# annotations](../../annotations/Prove.fs) cover
the trie, graph and distance examples. For `BinaryGrid` and the cell-set
overload of `ComponentCount`, [share the C# markers with F#](linked-lists.md#share-markers-between-projects).
The F# queue illustrates the same traversal. DotNetProve 0.1.27 skips
the compiled F# grid loop, so that claim remains open. The component proof
below covers the C# loop. The markers throw if they run, so don't call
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

<div class="fs-alt"></div>

```fsharp
/// Each child slot represents one lowercase letter.
[<Sealed; AllowNullLiteral>]
type private Node =
    val Children: Node[]
    val mutable IsWord: bool
    new() = { Children = Array.zeroCreate 26; IsWord = false }

/// A reachable node represents a prefix. The flag distinguishes complete words.
type Trie =
    val private root: Node
    new() = { root = Node() }

    /// Create only missing edges so repeated inserts preserve all existing words.
    member this.Insert(word: string) =
        let mutable node = this.root
        let mutable i = 0
        while i < word.Length do
            let slot = int word[i] - int 'a'
            if obj.ReferenceEquals(node.Children[slot], null) then node.Children[slot] <- Node()
            node <- node.Children[slot]
            i <- i + 1
        node.IsWord <- true

    member private this.Find(text: string) =
        let mutable node = this.root
        let mutable i = 0
        while not (obj.ReferenceEquals(node, null)) && i < text.Length do
            node <- node.Children[int text[i] - int 'a']
            i <- i + 1
        node

    /// A word must end at a marked node.
    member this.Search(word: string) =
        let node = this.Find(word)
        not (obj.ReferenceEquals(node, null)) && node.IsWord

    /// For a nonempty prefix the path alone suffices.
    member this.StartsWith(prefix: string) = not (obj.ReferenceEquals(this.Find(prefix), null))
```

The spec has no parameters and makes a single call to `Prove.PrefixSet`. It
compares the class with an ordinary set of strings:

```csharp
[Prove, NoThrow, NoOverflow]
static void PrefixTree() => Prove.PrefixSet<Trie>(
    nameof(Trie.Insert), nameof(Trie.Search), nameof(Trie.StartsWith),
    'a', 'z', 2000);
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses Trie above"
[<Prove; NoThrow; NoOverflow>]
let PrefixTree () =
    Prove.PrefixSet<Trie>(nameof Unchecked.defaultof<Trie>.Insert, nameof Unchecked.defaultof<Trie>.Search,
                          nameof Unchecked.defaultof<Trie>.StartsWith, 'a', 'z', 2000)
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

<div class="fs-alt"></div>

```fsharp
open System.Collections.Generic

let countRegions (grid: char[][]) =
    let rows, cols = grid.Length, grid[0].Length
    let visited = Array2D.zeroCreate<bool> rows cols
    let queue = Queue<int * int>()
    let directions = [| -1, 0; 1, 0; 0, -1; 0, 1 |]
    let mutable count = 0
    for r = 0 to rows - 1 do
        for c = 0 to cols - 1 do
            if grid[r][c] = '1' && not visited[r, c] then
                count <- count + 1
                visited[r, c] <- true
                queue.Enqueue((r, c))
                while queue.Count > 0 do
                    let x, y = queue.Dequeue()
                    for dr, dc in directions do
                        let nr, nc = x + dr, y + dc
                        if nr >= 0 && nr < rows && nc >= 0 && nc < cols &&
                           grid[nr][nc] = '1' && not visited[nr, nc] then
                            visited[nr, nc] <- true
                            queue.Enqueue((nr, nc))
    count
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

<div class="fs-alt"></div>

```fsharp no-check reason="Uses countRegions and the C# grid markers"
[<Prove; NoThrow; NoOverflow>]
let countsComponents (grid: char[][]) =
    Prove.Assume(Prove.BinaryGrid(grid, 300, 300))
    let land = Prove.Cells(grid, '1')
    let expected = Prove.ComponentCount(land, Adjacency.Orthogonal)
    countRegions grid = expected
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

## Searching a graph

Suppose you start in room 0. Room 0 has keys to rooms 1 and 2. Room 1
has another key to room 2, and room 2 has a key back to room 0. Room 3
has a key to room 0. Can you get into all four rooms?

| Room | Keys inside |
| --- | --- |
| 0 | 1, 2 |
| 1 | 2 |
| 2 | 0 |
| 3 | 0 |

You can only reach rooms 0, 1 and 2. The key inside room 3 works in
the wrong direction to get you there. The [F# spec](../../examples/algorithms/KeysAndRooms/Proof.fs)
compares the solution's answer with
`Prove.ReachableFrom(graph, 0).Count = graph.Count`. The starting room
counts even when it has no keys. You can also compare a method that returns
an integer with the size of the reachable set, as in
[AudienceSize](../../tests/csharp/GraphQueries.cs).

The verifier checks that the stack starts with room 0 marked, then checks
the loop on an arbitrary key. A first visit must mark the destination,
schedule it exactly once and change the counter by one. A second key
must leave the counter and stack alone. Each scheduled room is reachable
because its key came from a reachable room. When the stack empties, every
marked room has had its keys inspected. If any reachable room were missing,
the first missing room on a path would have a key in a room already
inspected. That step would have marked it.

For **undirected** connections, a search from a new starting vertex
covers one whole connected component. Take a matrix that connects cities
0 and 1 to each other and leaves city 2 isolated. Starting at city 0 marks
both 0 and 1. The outer loop skips city 1 and starts a second search at
city 2. The [C# spec](../../examples/algorithms/Provinces/Proof.cs)
compares the returned count with `Prove.ComponentCount(graph)`. Symmetry
matters here because a connection must work in both directions.

The [supported graph inputs and loops](../reference/arrays-and-spans.md#graph-traversals)
describe the assumptions and what happens when a check cannot establish
the result.

## Counting edges in a rooted tree

Consider three roads, `0 → 2`, `1 → 2` and `2 → 3`. Ignore the arrows
for a moment. Starting at 0 gives each other city exactly one parent,
the next city on its path to 0.

| Road | Parent of the destination | Points away from 0? |
| --- | --- | --- |
| 0 → 2 | 0 | Yes |
| 1 → 2 | 0 | No |
| 2 → 3 | 2 | Yes |

The two outward roads must change direction. Removing either one would
cut off a whole subtree. Reversing both lets every city follow its
parents to 0.

The [C# spec](../../examples/algorithms/ReorderRoutes/Proof.cs) and
[F# spec](../../examples/algorithms/ReorderRoutes/Proof.fs) get the
parent array from the input. For this example it is `[-1, 2, 0, 2]`.
The root has no parent, so its entry is −1.

```csharp
static int Outward(int[][] roads, int[] parent) =>
    System.Linq.Enumerable.Count(roads, road => parent[road[1]] == road[0]);

[Prove, NoThrow, NoOverflow]
static bool CountOutwardEdges(int n, int[][] roads)
{
    Prove.Assume(Prove.IsTree(n, roads, 50000));
    return new Solution().MinReorder(n, roads) == Outward(roads, Prove.TreeParents(n, roads, 0));
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses examples/algorithms/ReorderRoutes/Solution.fs"
open System

let private outward (roads: int[][]) (parent: int[]) =
    Linq.Enumerable.Count(roads, fun road -> parent[road[1]] = road[0])

[<Prove; NoThrow; NoOverflow>]
let CountOutwardEdges (n: int) (roads: int[][]) =
    Prove.Assume(Prove.IsTree(n, roads, 50000))
    Solution().MinReorder(n, roads) = outward roads (Prove.TreeParents(n, roads, 0))
```

The verifier checks that the implementation builds one list per city and
adds each road at both ends. It tracks which endpoint each entry records.
For a child, the loop must push the child with its actual parent and count
the road exactly when the predicate holds. For the parent, the loop must
leave the count and the stack unchanged. A tree has only one path from
the root to each vertex, so each child is scheduled exactly once.

Swapping the indices in the predicate counts roads pointing **toward**
the root. The [inward example](../../tests/node-traversal/EdgeLists.cs)
stores the destination in each list and checks this other direction.
See the [supported edge lists](../reference/arrays-and-spans.md#tree-edge-lists).

## Shortest distances on a grid

Imagine a row of five cells. A signal starts at both ends and moves one
cell per minute. How long does it take to reach the three relays?

| Position | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- |
| Role | Source | Relay | Relay | Relay | Source |
| Distance from the nearer source | 0 | 1 | 2 | 1 | 0 |

`Prove.Distances(sources, passable, targets, Adjacency.Orthogonal)`
gives one distance per target. Each step enters a passable cell by crossing
a shared side. The sources start at zero. Here the passable cells and
the targets are both the relays, so the result is `[1, 2, 1]`.
The last relay receives the signal after **two minutes**.

For [Rotting Oranges](../../examples/algorithms/RottingOranges/Proof.fs),
the sources are initially rotten cells and the targets are initially
fresh cells. An unreachable target has distance −1. The spec checks
for that value before taking the maximum. With no fresh cells, the
answer is zero. The [relay test](../../tests/csharp/GridDistances.cs)
uses different cell labels and tries the horizontal moves first.

For [Nearest Exit](../../examples/algorithms/NearestExit/Proof.cs),
the source is a single position, every open cell is passable and
the targets are all boundary positions. The spec keeps distances
greater than zero. This removes unreachable positions and the
entrance itself if it lies on the boundary. The smallest remaining
distance wins. With no qualifying positions, the answer is −1.

Both searches use a first-in, first-out queue. When the front is at
distance 3, all other pending positions are at distance 3 or 4. A new
neighbour gets distance 4. Any route that could have reached it in
three moves or fewer would have passed through a position at distance
2 or less, whose neighbours have already been checked. This is why
the first visit gives the shortest distance.

The verifier checks the compiled queue operations, the four moves
and the code that marks a cell on its first visit. The spec lives
outside the solution. See the [input and loop requirements](../reference/arrays-and-spans.md#grid-distances).
