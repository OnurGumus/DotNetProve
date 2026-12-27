// The marks dotnet-prove looks for, by name: copy this file into the project
// that holds your specs (or define the same names yourself). The concurrency, grid, prefix
// set and linked node markers throw at run time.

using System;
using System.Threading.Tasks;

/// <summary>Checks a specification for every allowed input. Checks direct call sites across supported awaits. A Boolean result must be true.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class ProveAttribute : Attribute;

/// <summary>Check how a public wrapper prepares the symbolic arrays supplied to its consumer.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class ProofProjectionAttribute : Attribute;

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

/// <summary>Find a finite command history reaching a state that satisfies this Boolean predicate, including the initial state.</summary>
[AttributeUsage(AttributeTargets.Method)]
sealed class ReachableAttribute : Attribute
{
    public ReachableAttribute(string transition, string initial) { }
}

/// <summary>Strengthens a StateMachine proof with a checked state predicate.</summary>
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

    /// <summary>Number of nodes on a longest root-to-leaf path, or zero for an empty binary tree.</summary>
    public static long TreeHeight<T>(T? root) where T : class =>
        throw new NotSupportedException("Proof marker for tree height");

    /// <summary>Count the nodes whose chosen field equals the maximum on the path from the root.</summary>
    public static long PathMaximumCount<T>(T? root, string field) where T : class =>
        throw new NotSupportedException("Proof marker for PathMaximumCount");

    /// <summary>Number of edges in a longest path alternating left and right, starting anywhere.</summary>
    public static long LongestAlternatingPath<T>(T? root) where T : class =>
        throw new NotSupportedException("Proof marker for LongestAlternatingPath");

    /// <summary>A nonempty tree whose selected Int32 field lies between minus bound and bound, inclusive.</summary>
    public static bool NonemptyTreeValues<T>(T? root, string field, int bound) where T : class =>
        throw new NotSupportedException("Proof marker for NonemptyTreeValues");

    /// <summary>One selected value per level, top to bottom, taken from its rightmost node.</summary>
    public static bool RightmostValues<T>(T? root, string field, System.Collections.Generic.IList<int> values) where T : class =>
        throw new NotSupportedException("Proof marker for RightmostValues");

    /// <summary>First one-based level with the largest sum of the selected field.</summary>
    public static int FirstMaximumLevel<T>(T? root, string field) where T : class =>
        throw new NotSupportedException("Proof marker for FirstMaximumLevel");

    /// <summary>Two distinct nonnull node identities both reachable from the root.</summary>
    public static bool DistinctTreeMembers<T>(T? root, T? p, T? q) where T : class =>
        throw new NotSupportedException("Proof marker for DistinctTreeMembers");

    /// <summary>The deepest node whose subtree contains both target identities, including itself.</summary>
    public static bool IsLowestCommonAncestor<T>(T? root, T? p, T? q, T? result) where T : class =>
        throw new NotSupportedException("Proof marker for IsLowestCommonAncestor");

    /// <summary>Count nonempty contiguous downward paths whose selected fields sum to target.</summary>
    public static int DownwardPathCount<T>(T? root, string field, int target) where T : class =>
        throw new NotSupportedException("Proof marker for DownwardPathCount");

    /// <summary>Number of nodes reachable through the links selected by IsTree.</summary>
    public static long TreeSize<T>(T? root) where T : class =>
        throw new NotSupportedException("Proof marker for tree size");

    /// <summary>Compare the array with the integer field of each leaf, left to right.</summary>
    public static bool SameLeafValues<T>(T? root, string field, int[] values) where T : class =>
        throw new NotSupportedException("Proof marker for leaf values");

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

    /// <summary>An acyclic chain with these values from head to tail. Use only in a ProofProjection method.</summary>
    public static T ChainWithValues<T>(int[] values, string next, string field) where T : class =>
        throw new NotSupportedException("Proof marker for ChainWithValues");

    /// <summary>A binary tree with these leaf values in left-to-right order. Use only in a ProofProjection method.</summary>
    public static T TreeWithLeaves<T>(int[] values, string left, string right, string field) where T : class =>
        throw new NotSupportedException("Proof marker for TreeWithLeaves");

    /// <summary>Read a proof-only argument supplied after the projected arrays, in zero-based order.</summary>
    public static T Observation<T>(int slot) =>
        throw new NotSupportedException("Proof marker for Observation");

    /// <summary>Any input whose ascending copy has these values, including repeated entries. Use only in a ProofProjection method.</summary>
    public static int[] BeforeSort(int[] sorted, int index) =>
        throw new NotSupportedException("Proof marker for BeforeSort");

    /// <summary>Any ordering of two-column rows represented by the aligned arrays in ascending end order. Use only in a ProofProjection method.</summary>
    public static int[][] RowsByEnd(int[] starts, int[] ends, int[] points, int[] groups, int index) =>
        throw new NotSupportedException("Proof marker for RowsByEnd");

    /// <summary>Compare the array with the signed integer field of every node in traversal order.</summary>
    public static bool SameValues<T>(T? head, string field, int[] values) where T : class =>
        throw new NotSupportedException("Proof marker for node values");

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

    /// <summary>Valid nested decimal repetitions of lowercase text within the encoded length, positive count and output bounds.</summary>
    public static bool EncodedText(string text, int maxLength, int maxRepeat, int maxOutput) =>
        throw new NotSupportedException("Proof marker for EncodedText");

    /// <summary>Each literal contributes itself and each k[body] contributes k copies of the recursively decoded body.</summary>
    public static bool DecodedText(string text, string result) =>
        throw new NotSupportedException("Proof marker for DecodedText");

    /// <summary>A string of zero to four digits from 2 through 9.</summary>
    public static bool KeypadDigits(string digits) =>
        throw new NotSupportedException("Proof marker for KeypadDigits");

    /// <summary>Exactly the keypad spellings in lexicographic order, with no words for empty input.</summary>
    public static bool KeypadWords(string digits, System.Collections.Generic.IList<string> words) =>
        throw new NotSupportedException("Proof marker for KeypadWords");

    /// <summary>A size from 2 through 9 and a target from 1 through 60.</summary>
    public static bool DigitSumInput(int k, int n) =>
        throw new NotSupportedException("Proof marker for DigitSumInput");

    /// <summary>Every increasing k-subset of digits 1 through 9 with sum n exactly once, in independent rows.</summary>
    public static bool DigitSubsets(int k, int n, System.Collections.Generic.IList<System.Collections.Generic.IList<int>> rows) =>
        throw new NotSupportedException("Proof marker for DigitSubsets");

    /// <summary>A nonempty seating of at most maxLength characters, each R or D.</summary>
    public static bool TwoPartySeats(string seats, int maxLength) =>
        throw new NotSupportedException("Proof marker for TwoPartySeats");

    /// <summary>Radiant or Dire under optimal play. Each turn bans one opponent and returns after the remaining live turns.</summary>
    public static bool OptimalParty(string seats, string result) =>
        throw new NotSupportedException("Proof marker for OptimalParty");

    /// <summary>Equal nonempty arrays of bounded nonnegative values and a selection size from one through their length.</summary>
    public static bool ScoredPairs(int[] values, int[] weights, int k, int maxLength, int maxValue) =>
        throw new NotSupportedException("Proof marker for ScoredPairs");

    /// <summary>Maximize the selected sum times the least selected weight over all k indices.</summary>
    public static bool MaximumScore(int[] values, int[] weights, int k, long result) =>
        throw new NotSupportedException("Proof marker for MaximumScore");

    /// <summary>Positive bounded worker costs with a legal hiring count and window width from one through the array length.</summary>
    public static bool HiringWindow(int[] costs, int k, int candidates, int maxLength, int maxCost) =>
        throw new NotSupportedException("Proof marker for HiringWindow");

    /// <summary>Sum k hires from the first or last candidates remaining, minimizing cost then original index.</summary>
    public static bool HiringCost(int[] costs, int k, int candidates, long result) =>
        throw new NotSupportedException("Proof marker for HiringCost");

    /// <summary>Nonempty bounded array of non-null strings and a nonempty bounded search word.</summary>
    public static bool ProductSearch(string[] products, string word, int maxProducts, int maxWordLength) =>
        throw new NotSupportedException("Proof marker for ProductSearch");

    /// <summary>Return the first three ordinal matches, or all if fewer, for every nonempty prefix of the word.</summary>
    public static bool PrefixSuggestions(string[] products, string word, System.Collections.Generic.IList<System.Collections.Generic.IList<string>> result) =>
        throw new NotSupportedException("Proof marker for PrefixSuggestions");

    /// <summary>At most maxLength nonzero signed entries, each of absolute value at most maxMagnitude.</summary>
    public static bool SignedLine(int[] items, int maxLength, int maxMagnitude) =>
        throw new NotSupportedException("Proof marker for SignedLine");

    /// <summary>Ordered survivors after all adjacent positive-negative collisions. Only the larger magnitude survives a collision. Equal magnitudes destroy both.</summary>
    public static bool CollisionSurvivors(int[] items, int[] result) =>
        throw new NotSupportedException("Proof marker for CollisionSurvivors");

    /// <summary>Nonempty rectangular grid of '.' and '+' with a two-index entrance on an open cell.</summary>
    public static bool Maze(char[][] grid, int[] entrance, int maxRows, int maxColumns) =>
        throw new NotSupportedException("Proof marker for Maze");

    /// <summary>Fewest orthogonal steps on open cells to a different boundary cell, or -1 if unreachable.</summary>
    public static int NearestBoundary(char[][] grid, int[] entrance) =>
        throw new NotSupportedException("Proof marker for NearestBoundary");

    /// <summary>Nonempty rectangular grid of distinct row arrays with obstacles (0), targets (1) and sources (2).</summary>
    public static bool SourceGrid(int[][] grid, int maxRows, int maxColumns) =>
        throw new NotSupportedException("Proof marker for SourceGrid");

    /// <summary>Maximum distance to a nearest source across targets, zero for no targets and -1 for unreachable targets.</summary>
    public static int CoverTime(int[][] grid) =>
        throw new NotSupportedException("Proof marker for CoverTime");

    /// <summary>Pairs of vertex indices orienting a tree on one to maxVertices vertices.</summary>
    public static bool OrientedTree(int vertices, int[][] edges, int maxVertices) =>
        throw new NotSupportedException("Proof marker for OrientedTree");

    /// <summary>Minimum number of edge reversals allowing all vertices to reach the root.</summary>
    public static int ReversalsToRoot(int vertices, int[][] edges, int root) =>
        throw new NotSupportedException("Proof marker for ReversalsToRoot");

    /// <summary>One to twenty consistent equations with finite positive values at most twenty, and one to twenty queries. Each pair contains two nonnull names.</summary>
    public static bool RatioNetwork(System.Collections.Generic.IList<System.Collections.Generic.IList<string>> edges, double[] values, System.Collections.Generic.IList<System.Collections.Generic.IList<string>> queries) =>
        throw new NotSupportedException("Proof marker for RatioNetwork");

    /// <summary>Nearest binary64 ratio for each query, or -1 for a missing name or a disconnected pair.</summary>
    public static bool RatioAnswers(System.Collections.Generic.IList<System.Collections.Generic.IList<string>> edges, double[] values, System.Collections.Generic.IList<System.Collections.Generic.IList<string>> queries, double[] answers) =>
        throw new NotSupportedException("Proof marker for RatioAnswers");

    /// <summary>One to maxVertices stable lists, indexed from zero, containing only valid vertex indices.</summary>
    public static bool AdjacencyLists(System.Collections.Generic.IList<System.Collections.Generic.IList<int>> edges, int maxVertices) =>
        throw new NotSupportedException("Proof marker for AdjacencyLists");

    /// <summary>Every vertex is reachable by a directed path from source, including paths of length zero.</summary>
    public static bool ReachesAll(System.Collections.Generic.IList<System.Collections.Generic.IList<int>> edges, int source) =>
        throw new NotSupportedException("Proof marker for ReachesAll");

    /// <summary>A symmetric square zero-one matrix with one to maxVertices rows. Self-loops are optional.</summary>
    public static bool UndirectedMatrix(int[][] edges, int maxVertices) =>
        throw new NotSupportedException("Proof marker for UndirectedMatrix");

    /// <summary>Number of connected components, including isolated vertices, in an undirected graph.</summary>
    public static int ComponentCount(int[][] edges) =>
        throw new NotSupportedException("Proof marker for ComponentCount");

    /// <summary>Nonempty rectangular rows of '0' and '1' within the given positive dimension limits.</summary>
    public static bool BinaryGrid(char[][] grid, int maxRows, int maxColumns) =>
        throw new NotSupportedException("Proof marker for binary grids");

    /// <summary>A proof-only selection of positions in a binary grid.</summary>
    public sealed class CellSet { internal CellSet() { } }

    /// <summary>Select every position containing the specified character, either '0' or '1'.</summary>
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

    /// <summary>Limits the proof to inputs where <paramref name="length"/> is at most <paramref name="bound"/>.</summary>
    /// <remarks>
    /// Use a nonnegative constant bound to unroll a loop. The result says nothing about longer inputs.
    /// </remarks>
    public static void UpTo(int length, int bound) { }

    /// <summary>States a condition that must hold before each loop test, including the final test.</summary>
    /// <remarks>
    /// Put invariants first in the loop body. For an optimized C# loop of the form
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
