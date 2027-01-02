// The marks dotnet-prove looks for, by name: copy this file into the project
// that holds your specs (or define the same names yourself). The concurrency, grid, prefix
// set and linked node markers throw at run time.

using System;
using System.Threading.Tasks;

/// <summary>Checks a specification for every allowed input. Checks direct call sites across supported awaits. A Boolean result must be true.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class ProveAttribute : Attribute;

/// <summary>Checks that exactly one Prove.Rule matches each allowed input and every row can match.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class DecisionTableAttribute : Attribute;

/// <summary>Checks a rule for every possible sequence of commands.</summary>
/// <remarks>
/// The first argument names the function that applies one command.
/// The second names the starting state or the function that creates it.
/// If you name a command in the third argument, the spec also receives
/// a Boolean that tells it whether that command has occurred.
/// </remarks>
[AttributeUsage(AttributeTargets.Method)]
sealed class StateMachineAttribute : Attribute
{
    public StateMachineAttribute(string transition, string initial) { }
    public StateMachineAttribute(string transition, string initial, string observed) { }
}

/// <summary>Check a state predicate or (before, command, action, after) rule over all finite histories.
/// The named functions decide(command, state) and fold(event, state) handle PersistEvent and DeferEvent.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class AggregateAttribute : Attribute
{
    public AggregateAttribute(string decide, string fold, string initial) { }
}

/// <summary>Find a finite command history reaching a state that satisfies this Boolean predicate, including the initial state.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class ReachableAttribute : Attribute
{
    public ReachableAttribute(string transition, string initial) { }
}

/// <summary>Strengthens a StateMachine or Aggregate proof with a checked state predicate.</summary>
/// <remarks>Name a pure static bool method taking the state in the same type.
/// The prover checks every named predicate initially and after each step.</remarks>
[AttributeUsage(AttributeTargets.Method, AllowMultiple = true)]
sealed class InvariantAttribute : Attribute
{
    public InvariantAttribute(string predicate) { }
}

/// <summary>Checks a Boolean spec across all modeled interleavings of two to four workers.</summary>
/// <remarks>Use optional int or bool inputs, leading Prove.Assume calls and one
/// Prove.Concurrent or Prove.ConcurrentAsync call. Assumes sequential consistency.</remarks>
[AttributeUsage(AttributeTargets.Method)]
sealed class ConcurrentProveAttribute : Attribute;

#nullable enable annotations
/// <summary>Expects a counterexample. To expect a skip, prefix the reason with <c>skipped:</c> and a space.</summary>
[AttributeUsage(AttributeTargets.Method | AttributeTargets.Constructor)]
sealed class ProveFailsAttribute(string? reason = null) : Attribute
{
    /// <summary>Text the expected diagnostic must contain, or null to accept any counterexample.</summary>
    public string? Reason { get; } = reason;
}
#nullable restore annotations

/// <summary>Requires separate storage for span and array inputs.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class SeparateInputsAttribute : Attribute;

/// <summary>Checks that no allowed input reaches an allocation.</summary>
[AttributeUsage(AttributeTargets.Method | AttributeTargets.Constructor)]
sealed class NoAllocAttribute : Attribute;

/// <summary>Checks that no modeled exception escapes on any allowed input.</summary>
[AttributeUsage(AttributeTargets.Method | AttributeTargets.Constructor)]
sealed class NoThrowAttribute : Attribute;

/// <summary>Checks that every allowed input throws exactly the specified exception type.</summary>
[AttributeUsage(AttributeTargets.Method | AttributeTargets.Constructor)]
sealed class MustThrowAttribute : Attribute
{
    public MustThrowAttribute(Type exceptionType) { }
}

/// <summary>Allows normal returns and the listed exact exception types. Repeat to allow more types.</summary>
[AttributeUsage(AttributeTargets.Method | AttributeTargets.Constructor, AllowMultiple = true)]
sealed class ThrowsAttribute : Attribute
{
    public ThrowsAttribute(Type exceptionType) { }
}

/// <summary>Check integer arithmetic for wraparound, even in unchecked builds.</summary>
[AttributeUsage(AttributeTargets.Method | AttributeTargets.Constructor)]
sealed class NoOverflowAttribute : Attribute;

/// <summary>The same arguments give the same result even when mutable static fields, clock readings or generated values change.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class DeterministicAttribute : Attribute;

#nullable disable annotations
/// <summary>Assume a pure, total static function over string, bool, char, integer and enum values. Mark the helper or name it as "Type::Method" on a Prove, ProveFails, StateMachine or Reachable spec. Proofs are conditional.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class OpaqueDeterministicAttribute : Attribute
{
    public OpaqueDeterministicAttribute() { }
    public OpaqueDeterministicAttribute(string helper) { }
}

/// <summary>Trust this method's Requires and Ensures for "Type::Method" (include the namespace if present), with the receiver first for instance calls and the awaited result for tasks. The body only shows that the contract is possible. Proofs that use it are conditional.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class AssumeContractAttribute(string target) : Attribute
{
    public string Target { get; } = target;
    /// <summary>Use this contract only while checking the named spec, including calls through helpers.</summary>
    public AssumeContractAttribute(string target, string forSpec) : this(target) { ForSpec = forSpec; }
    public string ForSpec { get; }
}

/// <summary>A trusted witness enabled only by Prove.UseContract in the function being checked.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class ContractModelAttribute(string target) : Attribute
{
    public string Target { get; } = target;
}

/// <summary>Execute this model symbolically in one named proof, or select it locally with Prove.UseContract.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class StatefulModelAttribute(string target) : Attribute
{
    public string Target { get; } = target;
    public StatefulModelAttribute(string target, string forSpec) : this(target) { ForSpec = forSpec; }
    public string ForSpec { get; }
}

/// <summary>Compare two pure static integer functions in the same type.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class EquivalentToAttribute(string reference) : Attribute
{
    public string Reference { get; } = reference;
}
#nullable restore annotations

/// <summary>Checks ownership transfers and borrows in this method and its direct helpers.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class CheckOwnershipAttribute : Attribute;

/// <summary>Requires every checked implementation to borrow its receiver for reading only.</summary>
[AttributeUsage(AttributeTargets.Method, Inherited = false)]
sealed class BorrowedReceiverAttribute : Attribute;

/// <summary>Trusts one external overload to borrow its receiver for reading only. Makes the proof conditional.</summary>
[AttributeUsage(AttributeTargets.Method, AllowMultiple = true, Inherited = false)]
sealed class AssumeBorrowedReceiverAttribute(Type declaringType, string method, params Type[] parameterTypes) : Attribute
{
    public Type DeclaringType { get; } = declaringType;
    public string Method { get; } = method;
    public Type[] ParameterTypes { get; } = parameterTypes;
}

/// <summary>Accepts the explicit receiver, value or opaque assumptions declared on this method.</summary>
[AttributeUsage(AttributeTargets.Method, Inherited = false)]
sealed class TrustedAttribute : Attribute;

/// <summary>Accepts a read-only receiver for one overload or every supported instance method declared by the type.</summary>
[AttributeUsage(AttributeTargets.Assembly, AllowMultiple = true)]
sealed class TrustBorrowedReceiverAttribute : Attribute
{
    public TrustBorrowedReceiverAttribute(Type declaringType) { }
    public TrustBorrowedReceiverAttribute(Type declaringType, string method, params Type[] parameterTypes) { }
}

/// <summary>Accepts a read-only receiver for supported property getters declared by the type.</summary>
[AttributeUsage(AttributeTargets.Assembly, AllowMultiple = true)]
sealed class TrustBorrowedGettersAttribute(Type declaringType) : Attribute
{
    public Type DeclaringType { get; } = declaringType;
}

/// <summary>Accepts the selected facts on the declaring type for proofs in this assembly.</summary>
[AttributeUsage(AttributeTargets.Assembly, AllowMultiple = true)]
sealed class TrustAttribute(Type declaringType, DotNetProve.Contracts contracts) : Attribute
{
    public Type DeclaringType { get; } = declaringType;
    public DotNetProve.Contracts Contracts { get; } = contracts;
}

/// <summary>Moves ownership into a parameter, into an instance field or back to the caller.</summary>
[AttributeUsage(AttributeTargets.Parameter | AttributeTargets.ReturnValue | AttributeTargets.Field)]
sealed class OwnedAttribute : Attribute;

/// <summary>Each queue or stack entry owns its mutable graph, disjoint from all other entries and the container.</summary>
[AttributeUsage(AttributeTargets.Parameter)]
sealed class OwnedElementsAttribute : Attribute;

/// <summary>Lends exclusive write access. A by-reference object or array variable may be replaced and must hold a live owner on normal return.</summary>
[AttributeUsage(AttributeTargets.Parameter)]
sealed class BorrowedMutAttribute : Attribute;

/// <summary>Lends read access to a reference or span for the call and any declared return borrow.</summary>
[AttributeUsage(AttributeTargets.Parameter)]
sealed class BorrowedAttribute : Attribute;

/// <summary>Ties a shared reference or read-only span to the named input sources.</summary>
[AttributeUsage(AttributeTargets.ReturnValue)]
sealed class BorrowedFromAttribute(params string[] sources) : Attribute
{
    public string[] Sources { get; } = sources;
}

/// <summary>Returns an exclusive loan from a named mutable input, its owned field or a slice of an array or span.</summary>
[AttributeUsage(AttributeTargets.ReturnValue)]
sealed class BorrowedMutFromAttribute(params string[] sources) : Attribute
{
    public string[] Sources { get; } = sources;
}

/// <summary>Checks that references from a ZeroCSharp object scope stay within its lifetime.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class NoEscapeAttribute : Attribute;

/// <summary>Which original child belongs at index i in a collection of length n?</summary>
enum ChildOrder
{
    /// <summary>Keep the child at index i.</summary>
    Original = 0,
    /// <summary>Take the child at index n - 1 - i, including null slots.</summary>
    Reverse = 1
}

/// <summary>Depth-first traversal in the child order declared by IsTree.</summary>
enum TreeOrder
{
    /// <summary>Visit the root, then each child subtree.</summary>
    PreOrder = 0,
    /// <summary>Keep only nodes without children, in traversal order.</summary>
    Leaves = 1
}

/// <summary>Whether the left endpoint is included. The right endpoint is always included.</summary>
enum IntervalBounds
{
    OpenClosed = 0,
    Closed = 1
}

/// <summary>Which pairs of cells share an edge in the connectivity graph?</summary>
enum Adjacency
{
    /// <summary>Cells must share a side.</summary>
    Orthogonal = 0,
    /// <summary>Cells may share a side or a corner.</summary>
    EightWay = 1
}

/// <summary>Marks assumptions and proof obligations for DotNetProve. Some proof markers throw at runtime.</summary>
static class Prove
{
#nullable enable annotations
    /// <summary>Ordinary pairs with consistent positive binary64 weights and bounded edge and query counts.</summary>
    public static bool ConsistentWeights(System.Collections.Generic.IList<System.Collections.Generic.IList<string>> edges, double[] weights,
        System.Collections.Generic.IList<System.Collections.Generic.IList<string>> queries, int maxEdges, int maxQueries, int maxWeight) =>
        throw new NotSupportedException("Proof marker for ConsistentWeights");

    /// <summary>Round the exact product along a path once. Missing or disconnected endpoints give -1.</summary>
    public static double[] RelativeWeights(System.Collections.Generic.IList<System.Collections.Generic.IList<string>> edges, double[] weights, System.Collections.Generic.IList<System.Collections.Generic.IList<string>> queries) =>
        throw new NotSupportedException("Proof marker for RelativeWeights");

#if !ZERO || ZERO_DOTNET_BCL
    // The native Zero core library has no System.Tuple.
    /// <summary>Check a balanced stack fold and evaluate its compiled transition at an arbitrary step.</summary>
    public static Tuple<string, int> FrameStep<T>(string text, int count, string parent, int times, char token,
        string method, int maximumLength, char open, char close) =>
        throw new NotSupportedException("Proof marker for FrameStep");
#endif

    /// <summary>Range over the inclusive integer interval in a finite Boolean proof.</summary>
    public static int EachInt(int minimum, int maximum) => throw new NotSupportedException("Proof marker for EachInt");

    /// <summary>Range over all strings on an alphabet between two inclusive lengths.</summary>
    public static string EachString(string alphabet, int minimum, int maximum) =>
        throw new NotSupportedException("Proof marker for EachString");

    /// <summary>Finite tree through a non-null T[] or List&lt;T&gt; field. Slots may be null.
    /// Non-null nodes have unique paths. Nonempty collections belong to one node each.</summary>
    public static bool IsTree<T>(T? root, string children) where T : class =>
        throw new NotSupportedException("Proof marker for child collections");

    /// <summary>Two nullable nodes in a finite forest. Each node owns its child list and has at most one parent.
    /// The two inputs may be identical or one may be an ancestor of the other.</summary>
    public static bool IsForest<T>(T? source, T? destination, string children) where T : class =>
        throw new NotSupportedException("Proof marker for child lists in a forest");

    /// <summary>Both parents exist, from selects a slot, to is a valid insertion index after removal,
    /// and the destination is outside the selected subtree.</summary>
    public static bool CanMoveChild<T>(T? source, int from, T? destination, int to) where T : class =>
        throw new NotSupportedException("Proof marker for a legal subtree move");

    /// <summary>Snapshot the node identities and child lists reachable from both forest inputs.</summary>
    public static TreeImage<T> ForestNodes<T>(T? source, T? destination) where T : class =>
        throw new NotSupportedException("Proof marker for a forest snapshot");

    /// <summary>Transfer exactly the selected slot, preserving ownership and sibling order.
    /// The insertion index is measured after removal. Invalid moves leave both trees unchanged.</summary>
    public static bool ChildMoved<T>(T? source, int from, T? destination, int to, TreeImage<T> before) where T : class =>
        throw new NotSupportedException("Proof marker for subtree movement");

    /// <summary>The trees share no nodes or mutable child collections. Empty arrays may be shared.</summary>
    public static bool DisjointTrees<T>(T? root, T? child) where T : class =>
        throw new NotSupportedException("Proof marker for separate trees");

    /// <summary>The root exists and index selects an existing slot, including a null slot.</summary>
    public static bool HasChildSlot<T>(T? root, int index) where T : class =>
        throw new NotSupportedException("Proof marker for child positions");

    /// <summary>The root exists and index is between zero and the child count, inclusive.</summary>
    public static bool CanInsertChild<T>(T? root, int index) where T : class =>
        throw new NotSupportedException("Proof marker for insertion positions");

    /// <summary>Insert child at the root, preserving every other slot in order. Invalid positions leave the tree unchanged.</summary>
    public static bool ChildInserted<T>(T? result, TreeImage<T> before, int index, T? child) where T : class =>
        throw new NotSupportedException("Proof marker for child insertion");

    /// <summary>Remove the root slot at index. Invalid positions leave the tree unchanged.</summary>
    public static bool ChildRemoved<T>(T? result, TreeImage<T> before, int index) where T : class =>
        throw new NotSupportedException("Proof marker for child removal");

    /// <summary>Replace the root slot at index with child. Invalid positions leave the tree unchanged.</summary>
    public static bool ChildReplaced<T>(T? result, TreeImage<T> before, int index, T? child) where T : class =>
        throw new NotSupportedException("Proof marker for child replacement");

    /// <summary>Remove the slot at index where present at every retained node, preserving all other slots in order.</summary>
    public static bool ChildRemovedAtEveryNode<T>(T? result, TreeImage<T> before, int index) where T : class =>
        throw new NotSupportedException("Proof marker for recursive child removal");

    /// <summary>Both links form a finite tree. No node has two paths from the root.</summary>
    public static bool IsTree<T>(T? root, string left, string right) where T : class =>
        throw new NotSupportedException("Proof marker for binary trees");

    /// <summary>All named links form a finite tree with a unique path to each reachable node.</summary>
    public static bool IsTree<T>(T? root, string first, string second, params string[] rest) where T : class =>
        throw new NotSupportedException("Proof marker for trees");

    /// <summary>The Int32 keys visited left, root, right are strictly increasing. Empty trees qualify.</summary>
    public static bool StrictlyIncreasingInOrder<T>(T? root, string key) where T : class =>
        throw new NotSupportedException("Proof marker for in-order keys");

    /// <summary>Nonempty rectangular grid within the two positive dimension limits.</summary>
    public static bool Rectangular(char[][] grid, int maxRows, int maxColumns) =>
        throw new NotSupportedException("Proof marker for Rectangular");

    /// <summary>Nonempty rectangular grid within the two positive dimension limits.</summary>
    public static bool Rectangular(int[][] grid, int maxRows, int maxColumns) =>
        throw new NotSupportedException("Proof marker for Rectangular");

    /// <summary>No two row positions refer to the same array.</summary>
    public static bool DisjointRows(int[][] grid) =>
        throw new NotSupportedException("Proof marker for DisjointRows");

    /// <summary>An in-bounds row and column pair holding the given value.</summary>
    public static bool IsCell(char[][] grid, int[] position, char value) =>
        throw new NotSupportedException("Proof marker for IsCell");

    /// <summary>Select one position by its row and column.</summary>
    public static CellSet Cell(char[][] grid, int[] position) =>
        throw new NotSupportedException("Proof marker for Cell");

    /// <summary>Select all positions on the outer boundary.</summary>
    public static CellSet Boundary(char[][] grid) =>
        throw new NotSupportedException("Proof marker for Boundary");

    /// <summary>Select every position with the given value.</summary>
    public static CellSet Cells(int[][] grid, int value) =>
        throw new NotSupportedException("Proof marker for Cells");

    /// <summary>Shortest distance to each target in row order, starting at any source and entering only passable cells. Unreachable targets give -1.</summary>
    public static int[] Distances(CellSet sources, CellSet passable, CellSet targets, Adjacency adjacency) =>
        throw new NotSupportedException("Proof marker for Distances");

    /// <summary>Sum the minima removed one at a time, breaking ties by position.
    /// Eligibility receives the numbers of remaining entries before and after an entry.</summary>
    public static long SumOfRemovedMinima(int[] values, int count, Func<int, int, bool> eligible) =>
        throw new NotSupportedException("Proof marker for repeated selection");

    /// <summary>A proof-only choice of distinct array positions.</summary>
    public sealed class Subset { internal Subset() { } }

    /// <summary>Largest score attained by choosing count distinct positions from [0, length).
    /// The choice must be nonempty and fit the range.</summary>
    public static long MaxOverSubsets(int length, int count, Func<Subset, long> score) =>
        throw new NotSupportedException("Proof marker for subset scores");

    /// <summary>Sum the entries at the chosen positions.</summary>
    public static long Sum(int[] values, Subset choice) =>
        throw new NotSupportedException("Proof marker for a subset sum");

    /// <summary>Least entry at the chosen positions.</summary>
    public static int Min(int[] values, Subset choice) =>
        throw new NotSupportedException("Proof marker for a subset minimum");

    /// <summary>Sum the largest min(length, count) entries of the first length Int32s.
    /// Count equal entries separately. A nonpositive count gives zero.</summary>
    public static long SumLargest(int[] values, int length, int count) =>
        throw new NotSupportedException("Proof marker for SumLargest");

    /// <summary>Zero-based position in ascending order, breaking ties by original index.</summary>
    public static int SortedIndex(int[] values, int index) =>
        throw new NotSupportedException("Proof marker for SortedIndex");

    /// <summary>One to maxCount rows, each a pair of integer endpoints with start strictly below end.</summary>
    public static bool Intervals(int[][] ranges, int maxCount) =>
        throw new NotSupportedException("Proof marker for Intervals");

    /// <summary>There are count pairwise disjoint intervals and count points that together meet every interval.</summary>
    public static bool PackingAndCover(int[][] ranges, IntervalBounds bounds, int count) =>
        throw new NotSupportedException("Proof marker for PackingAndCover");

    /// <summary>Nonempty stable lists with at most maxVertices rows and valid zero-based destinations.</summary>
    public static bool IsAdjacencyList(System.Collections.Generic.IList<System.Collections.Generic.IList<int>> graph, int maxVertices) =>
        throw new NotSupportedException("Proof marker for IsAdjacencyList");

    /// <summary>Nonempty square symmetric matrix of zeros and ones with at most maxVertices rows.</summary>
    public static bool IsUndirectedMatrix(int[][] graph, int maxVertices) =>
        throw new NotSupportedException("Proof marker for IsUndirectedMatrix");

    /// <summary>Vertices reachable by directed paths, including the source itself.</summary>
    public static System.Collections.Generic.HashSet<int> ReachableFrom(System.Collections.Generic.IList<System.Collections.Generic.IList<int>> graph, int source) =>
        throw new NotSupportedException("Proof marker for ReachableFrom");

    /// <summary>Number of connected components of an undirected adjacency matrix.</summary>
    public static int ComponentCount(int[][] graph) =>
        throw new NotSupportedException("Proof marker for ComponentCount");

    /// <summary>Pairs of vertices form a tree on 0..n-1 ignoring edge direction, with 1 &lt;= n &lt;= limit.</summary>
    public static bool IsTree(int n, int[][] edges, int limit) =>
        throw new NotSupportedException("Proof marker for a tree edge list");

    /// <summary>Parent of each vertex in the undirected tree, with -1 at the root.</summary>
    public static int[] TreeParents(int n, int[][] edges, int root) =>
        throw new NotSupportedException("Proof marker for tree parents");

    /// <summary>Visit each node after its children in the order declared by IsTree.</summary>
    public static System.Collections.Generic.IEnumerable<T> PostOrder<T>(T? root) where T : class =>
        throw new NotSupportedException("Proof marker for postorder traversal");

    /// <summary>Snapshot Int32 keys in traversal order, preserving duplicates.</summary>
    public static int[] TreeValues<T>(T? root, string key, TreeOrder order) where T : class =>
        throw new NotSupportedException("Proof marker for tree values");

    /// <summary>Snapshot integer values by depth, in the child order declared by IsTree.</summary>
    public static int[][] TreeLevels<T>(T? root, string key) where T : class =>
        throw new NotSupportedException("Proof marker for tree levels");

    /// <summary>Snapshot the set of Int32 keys reachable via the two links selected by IsTree.</summary>
    public static System.Collections.Generic.HashSet<int> TreeKeys<T>(T? root, string key) where T : class =>
        throw new NotSupportedException("Proof marker for tree keys");

    public sealed class TreeImage<T> where T : class { internal TreeImage() { } }

    /// <summary>Snapshot node identities and all links selected by IsTree.</summary>
    public static TreeImage<T> TreeNodes<T>(T? root) where T : class =>
        throw new NotSupportedException("Proof marker for tree snapshots");

    /// <summary>Same root and identities, with child order reversed at every node.</summary>
    public static bool Mirrored<T>(T? result, TreeImage<T> before) where T : class =>
        PermutedChildren(result, before, ChildOrder.Reverse);

    /// <summary>Keep the root and every node identity. Apply the order independently
    /// to each node's child fields, array or list, using that node's own length.</summary>
    public static bool PermutedChildren<T>(T? result, TreeImage<T> before, ChildOrder order) where T : class =>
        throw new NotSupportedException("Proof marker for child order");

    /// <summary>Same root and identities. At each node, each output slot receives the named original child.</summary>
    public static bool PermutedChildren<T>(T? result, TreeImage<T> before, params string[] sources) where T : class =>
        throw new NotSupportedException("Proof marker for child permutations");

    /// <summary>Same root, node identities and child links.</summary>
    public static bool SameTree<T>(T? result, TreeImage<T> before) where T : class =>
        PermutedChildren(result, before, ChildOrder.Original);

    /// <summary>Following the named field reaches null without revisiting a node. Null is the empty chain.</summary>
    public static bool Acyclic<T>(T? head, string link) where T : class =>
        throw new NotSupportedException("Proof marker for acyclic links");

    /// <summary>The two chains have no node in common. Either may be empty.</summary>
    public static bool Disjoint<T>(T? a, T? b) where T : class =>
        throw new NotSupportedException("Proof marker for disjoint chains");

    /// <summary>The chain ends in null and the named Int32 field is nondecreasing.</summary>
    public static bool Sorted<T>(T? head, string key) where T : class =>
        throw new NotSupportedException("Proof marker for sorted chains");

    /// <summary>The chain ends in null and contains each expected identity exactly once, in any order.</summary>
    public static bool SameNodeSet<T>(T? result, System.Collections.Generic.IEnumerable<T> expected) where T : class =>
        throw new NotSupportedException("Proof marker for node membership");

    /// <summary>Snapshot the node identities along the link selected by Acyclic.</summary>
    public static System.Collections.Generic.IEnumerable<T> Nodes<T>(T? head) where T : class =>
        throw new NotSupportedException("Proof marker for node identities");

    /// <summary>The result follows exactly these identities in order and ends in null.</summary>
    public static bool SameNodes<T>(T? result, System.Collections.Generic.IEnumerable<T> expected) where T : class =>
        throw new NotSupportedException("Proof marker for node identity and order");
#nullable restore annotations

    /// <summary>Check a fresh string index against a set for every sequential history of these three operations.
    /// Words and prefixes have lengths from one to maxLength and characters from first through last inclusive.</summary>
    public static void PrefixSet<T>(string insert, string contains, string startsWith, char first, char last, int maxLength)
        where T : new() => throw new NotSupportedException("Proof marker for prefix sets");

    /// <summary>A proof-only sequence of integer scores. No array of scores is allocated.</summary>
    public readonly ref struct Scores { }

    /// <summary>All complete, overlapping substrings of one width, in start order.</summary>
    public readonly ref struct TextWindows { }

    /// <summary>Choose every substring of the given positive width, which must fit the text.</summary>
    public static TextWindows Windows(string text, int width) =>
        throw new NotSupportedException("Proof marker for text windows");

    /// <summary>Score each window by the number of positions matching the literal character set.
    /// Repeated letters in the set still count each position only once.</summary>
    public static Scores Count(TextWindows windows, string characters) =>
        throw new NotSupportedException("Proof marker for counts per window");

    /// <summary>All complete, overlapping blocks of integers of one width, in start order.</summary>
    public readonly ref struct IntWindows { }

    /// <summary>Choose every contiguous block of the given positive width, which must fit the array.
    /// Keep the array unchanged until the scores have been reduced.</summary>
    public static IntWindows Windows(int[] values, int width) =>
        throw new NotSupportedException("Proof marker for integer windows");

    /// <summary>Score each window by its integer sum. The prover checks that each
    /// entry times the width fits in Int32, a sufficient bound for every partial sum.</summary>
    public static Scores Sum(IntWindows windows) =>
        throw new NotSupportedException("Proof marker for sums per window");

    /// <summary>The largest score, attained by at least one candidate.</summary>
    public static int Max(Scores scores) =>
        throw new NotSupportedException("Proof marker for a maximum");

    /// <summary>The smallest score, attained by at least one candidate.</summary>
    public static int Min(Scores scores) =>
        throw new NotSupportedException("Proof marker for a minimum");

    /// <summary>Maximum number of positions matching any character in the literal
    /// set across all substrings of the specified positive width. The width must
    /// fit the text. Each matching position counts once, even for repeated letters.</summary>
    public static int MaxWindowCount(string text, int width, string characters) =>
        Max(Count(Windows(text, width), characters));

    /// <summary>Nonempty rectangular rows of '0' and '1' within the given positive dimension limits.</summary>
    public static bool BinaryGrid(char[][] grid, int maxRows, int maxColumns) =>
        throw new NotSupportedException("Proof marker for binary grids");

    /// <summary>A proof-only selection of positions in a grid.</summary>
    public sealed class CellSet { internal CellSet() { } }

    /// <summary>Select every position containing the specified character.</summary>
    public static CellSet Cells(char[][] grid, char value) =>
        throw new NotSupportedException("Proof marker for grid cells");

    /// <summary>Count the connected groups of selected cells. A path may only visit selected cells.</summary>
    public static int ComponentCount(CellSet cells, Adjacency adjacency) =>
        throw new NotSupportedException("Proof marker for component counts");

    /// <summary>Number of components of the selected character under horizontal and vertical adjacency.</summary>
    public static int Components4(char[][] grid, char land) =>
        ComponentCount(Cells(grid, land), Adjacency.Orthogonal);

    /// <summary>Declares a named decision table row. Exactly one row must match each input.</summary>
    public static void Rule(string name, bool matches) { }

    // Proof markers only. Never run the workers as a sequential fallback.
    public static (T, U) Concurrent<T, U>(Func<T> first, Func<U> second) =>
        throw new NotSupportedException("Prove.Concurrent is a proof marker");

    public static void Concurrent(Action first, Action second) =>
        throw new NotSupportedException("Prove.Concurrent is a proof marker");

    public static (T, U, V) Concurrent<T, U, V>(Func<T> first, Func<U> second, Func<V> third) =>
        throw new NotSupportedException("Prove.Concurrent is a proof marker");

    public static void Concurrent(Action first, Action second, Action third) =>
        throw new NotSupportedException("Prove.Concurrent is a proof marker");

    public static (T, U, V, W) Concurrent<T, U, V, W>(Func<T> first, Func<U> second, Func<V> third, Func<W> fourth) =>
        throw new NotSupportedException("Prove.Concurrent is a proof marker");

    public static void Concurrent(Action first, Action second, Action third, Action fourth) =>
        throw new NotSupportedException("Prove.Concurrent is a proof marker");

    // The proof joins the tasks and returns their results in argument order.
    public static (T, U) ConcurrentAsync<T, U>(Func<Task<T>> first, Func<Task<U>> second) =>
        throw new NotSupportedException("Prove.ConcurrentAsync is a proof marker");

    public static void ConcurrentAsync(Func<Task> first, Func<Task> second) =>
        throw new NotSupportedException("Prove.ConcurrentAsync is a proof marker");

    public static (T, U, V) ConcurrentAsync<T, U, V>(Func<Task<T>> first, Func<Task<U>> second, Func<Task<V>> third) =>
        throw new NotSupportedException("Prove.ConcurrentAsync is a proof marker");

    public static void ConcurrentAsync(Func<Task> first, Func<Task> second, Func<Task> third) =>
        throw new NotSupportedException("Prove.ConcurrentAsync is a proof marker");

    public static (T, U, V, W) ConcurrentAsync<T, U, V, W>(Func<Task<T>> first, Func<Task<U>> second, Func<Task<V>> third, Func<Task<W>> fourth) =>
        throw new NotSupportedException("Prove.ConcurrentAsync is a proof marker");

    public static void ConcurrentAsync(Func<Task> first, Func<Task> second, Func<Task> third, Func<Task> fourth) =>
        throw new NotSupportedException("Prove.ConcurrentAsync is a proof marker");

    /// <summary>DotNetProve considers only paths where this condition is true.</summary>
    /// <remarks>If the assumption appears in the contract block, callers must establish it.
    /// In a helper it is taken on trust and proofs that need it are conditional.</remarks>
    public static void Assume(bool c) { }

    /// <summary>After Requires and Ensures, select a ContractModel witness by name for this implementation.</summary>
    [System.Diagnostics.Conditional("CONTRACTS_FULL")]
    public static void UseContract(string witness) { }

    /// <summary>Read an integer from a proof-local store. Unwritten keys have value zero.</summary>
    public static int ModelRead(string store, int key) => throw new NotSupportedException("Only in a StatefulModel");

    /// <summary>Update a proof-local store from a StatefulModel.</summary>
    public static void ModelWrite(string store, int key, int value) => throw new NotSupportedException("Only in a StatefulModel");

    /// <summary>Check the number of calls to Type::Method so far on this path.</summary>
    public static void CalledExactly(string target, int count) { }
    public static void CalledExactlyOnce(string target) { }
    public static void NeverCalled(string target) { }

    /// <summary>Both targets must have been called, and all calls to first must precede all calls to second.</summary>
    public static void CalledBefore(string first, string second) { }

    /// <summary>Calls so far to the listed methods must match this nonempty sequence exactly, including repetitions.</summary>
    public static void CalledInSequence(params string[] targets) { }

    /// <summary>Match this invocation's exact arguments at its position in CalledInSequence.</summary>
    public static string Call(string target) => target;
    public static string Call<T1>(string target, T1 arg1) => target;
    public static string Call<T1, T2>(string target, T1 arg1, T2 arg2) => target;
    public static string Call<T1, T2, T3>(string target, T1 arg1, T2 arg2, T3 arg3) => target;
    public static string Call<T1, T2, T3, T4>(string target, T1 arg1, T2 arg2, T3 arg3, T4 arg4) => target;

    /// <summary>Supply a reusable proof-only response for a matching call.</summary>
    public static void Setup(string response) => throw new NotSupportedException();
    /// <summary>Supply ordered responses. Each step must be consumed exactly once.</summary>
    public static void SetupSequence(params string[] responses) => throw new NotSupportedException();
    /// <summary>Capture a result when the setup is evaluated.</summary>
    public static string Returns<T>(this string call, T value) => call;
    /// <summary>Allow any result satisfying this predicate on each call.</summary>
    public static string Returns<T>(this string call, Func<T, bool> predicate) => call;
    /// <summary>Compute each response from the actual arguments in declaration order.</summary>
    public static string Returns<T1, TResult>(this string call, Func<T1, TResult> response) => call;
    public static string Returns<T1, T2, TResult>(this string call, Func<T1, T2, TResult> response) => call;
    public static string Returns<T1, T2, T3, TResult>(this string call, Func<T1, T2, T3, TResult> response) => call;
    public static string Returns<T1, T2, T3, T4, TResult>(this string call, Func<T1, T2, T3, T4, TResult> response) => call;
    public static string Throws<T>(this string call) where T : Exception => call;
    /// <summary>Throw when the actual arguments satisfy the condition. Follow with Returns for other calls.</summary>
    public static string ThrowsWhen<TException>(this string call, Func<int, bool> condition) where TException : Exception => call;
    public static string ThrowsWhen<TException>(this string call, Func<int, int, bool> condition) where TException : Exception => call;
    public static string ThrowsWhen<TException>(this string call, Func<int, int, int, bool> condition) where TException : Exception => call;
    public static string ThrowsWhen<TException>(this string call, Func<int, int, int, int, bool> condition) where TException : Exception => call;
    public static string ThrowsWhen<TException, T1>(this string call, Func<T1, bool> condition) where TException : Exception => call;
    public static string ThrowsWhen<TException, T1, T2>(this string call, Func<T1, T2, bool> condition) where TException : Exception => call;
    public static string ThrowsWhen<TException, T1, T2, T3>(this string call, Func<T1, T2, T3, bool> condition) where TException : Exception => call;
    public static string ThrowsWhen<TException, T1, T2, T3, T4>(this string call, Func<T1, T2, T3, T4, bool> condition) where TException : Exception => call;
    public static T Any<T>() => default!;
    public static int Between(int low, int high) => low;
    public static T Matching<T>(Func<T, bool> predicate) => default!;

    /// <summary>At least one call so far must match all the expected arguments.</summary>
    public static void CalledWith<T1>(string target, T1 arg1) { }
    public static void CalledWith<T1, T2>(string target, T1 arg1, T2 arg2) { }
    public static void CalledWith<T1, T2, T3>(string target, T1 arg1, T2 arg2, T3 arg3) { }
    public static void CalledWith<T1, T2, T3, T4>(string target, T1 arg1, T2 arg2, T3 arg3, T4 arg4) { }

    /// <summary>At least one call must have occurred and every call so far must match all the expected arguments.</summary>
    public static void AlwaysCalledWith<T1>(string target, T1 arg1) { }
    public static void AlwaysCalledWith<T1, T2>(string target, T1 arg1, T2 arg2) { }
    public static void AlwaysCalledWith<T1, T2, T3>(string target, T1 arg1, T2 arg2, T3 arg3) { }
    public static void AlwaysCalledWith<T1, T2, T3, T4>(string target, T1 arg1, T2 arg2, T3 arg3, T4 arg4) { }

    /// <summary>No call so far may match all the expected arguments.</summary>
    public static void NeverCalledWith<T1>(string target, T1 arg1) { }
    public static void NeverCalledWith<T1, T2>(string target, T1 arg1, T2 arg2) { }
    public static void NeverCalledWith<T1, T2, T3>(string target, T1 arg1, T2 arg2, T3 arg3) { }
    public static void NeverCalledWith<T1, T2, T3, T4>(string target, T1 arg1, T2 arg2, T3 arg3, T4 arg4) { }

    /// <summary>Limits the proof to inputs where <paramref name="length"/> is at most <paramref name="bound"/>.</summary>
    /// <remarks>
    /// Use a nonnegative constant bound to unroll a loop. The result says nothing about longer inputs.
    /// </remarks>
    public static void UpTo(int length, int bound) { }

    /// <summary>States a condition that must hold before each loop test, including the final test.</summary>
    /// <remarks>
    /// Put invariants first in the loop body. In a checked async while loop, use local
    /// values and a read-only test. No termination measure is needed for that check.
    /// For an optimized synchronous C# loop of the form
    /// <c>for (int i = 0; i &lt; n; i++)</c>, the prover can infer the index bounds
    /// and remaining distance. Otherwise follow the invariants with <c>Prove.Decreases</c>.
    /// </remarks>
    public static void Invariant(bool condition) { }

    /// <summary>Gives a termination measure for recursion or a loop.</summary>
    /// <remarks>
    /// Use a nonnegative value that strictly decreases on each recursive call or return to the loop test.
    /// </remarks>
    public static void Decreases(long measure) { }

    /// <summary>Allows a method or loop to write to a range of array elements.</summary>
    /// <remarks>
    /// The range includes <c>fromInclusive</c> and excludes <c>toExclusive</c>.
    /// Equal bounds permit no writes. Define <c>CONTRACTS_FULL</c> to retain this call.
    /// </remarks>
    [System.Diagnostics.Conditional("CONTRACTS_FULL")]
    public static void Modifies<T>(T[] array, int fromInclusive, int toExclusive) { }

    /// <summary>Declare an empty write range, equivalent to Modifies(array, 0, 0).
    /// Other declared ranges still permit writes. Define CONTRACTS_FULL to keep this call.</summary>
    /// <remarks>Proof-only marker. An older prover that inlines the body must fail rather
    /// than silently treating the write restriction as an empty helper.</remarks>
    [System.Diagnostics.Conditional("CONTRACTS_FULL")]
    public static void ReadOnly<T>(T[] array) =>
        throw new NotSupportedException("Prove.ReadOnly requires a prover that supports read-only frames");

    /// <summary>Entry k sums the first k values, including the empty prefix at zero.</summary>
    /// <remarks>Ordinary checked code. Call before the scan and keep both arrays unchanged.</remarks>
    public static int[] PrefixSums(int[] values)
    {
        var sums = new int[checked(values.Length + 1)];
        for (int i = 0; i < values.Length; i++)
            sums[i + 1] = checked(sums[i] + values[i]);
        return sums;
    }

    /// <summary>Check the inclusive length bounds of an integer array.</summary>
    public static bool LengthBetween(int[] values, int minimum, int maximum) =>
        minimum <= values.Length && values.Length <= maximum;

    /// <summary>Check inclusive bounds on every element. An empty array satisfies the predicate.</summary>
    public static bool AllBetween(int[] values, int minimum, int maximum) =>
        System.Diagnostics.Contracts.Contract.ForAll(0, values.Length, i => minimum <= values[i] && values[i] <= maximum);

    /// <summary>Each byte value must occur just as often in the array after the call as before it.</summary>
    /// <remarks>
    /// The check covers the whole array. Define <c>CONTRACTS_FULL</c> to retain this call.
    /// </remarks>
    [System.Diagnostics.Conditional("CONTRACTS_FULL")]
    public static void EnsuresPermutation(byte[] a) { }
}

/// <summary>Requires the supplied dictionary or set to use the default key comparer.</summary>
[AttributeUsage(AttributeTargets.Parameter)]
sealed class DefaultComparerAttribute : Attribute;

namespace DotNetProve
{
    /// <summary>Facts accepted by an assembly trust rule. Opaque helpers require all three guarantees.</summary>
    [Flags]
    enum Contracts
    {
        BorrowedReceiver = 1, AssumeContract = 2, Pure = 4, Deterministic = 8,
        NoThrow = 16, NoAlloc = 32, OpaqueDeterministic = Pure | Deterministic | NoThrow,
        /// <summary>Trust effects and declared contracts at calls. Undeclared results remain unknown.</summary>
        All = 64
    }
}
