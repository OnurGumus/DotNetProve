// The marks dotnet-prove looks for, by name: copy this file first in the
// compile order of the project that holds your F# specs. In
// the global namespace: Prove.Assume is found as "Prove::Assume", so Prove
// can't be nested in a module.
namespace global

open System
open System.Threading.Tasks
open System.Runtime.CompilerServices

/// <summary>Excludes a method or property with intentional effects from <c>--fsharp-purity</c>.</summary>
[<AttributeUsage(AttributeTargets.Method ||| AttributeTargets.Property)>]
type ImpureAttribute() = inherit Attribute()

/// <summary>Checks a specification for every allowed input. Checks direct call sites across supported awaits. A Boolean result must be true.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type ProveAttribute() = inherit Attribute()

/// <summary>Check how a public wrapper prepares the symbolic arrays supplied to its consumer.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type ProofProjectionAttribute() = inherit Attribute()

/// <summary>Checks that exactly one Prove.Rule matches each allowed input and every row can match.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type DecisionTableAttribute() = inherit Attribute()

/// <summary>Checks a rule for every possible sequence of commands.</summary>
/// <remarks>
/// The first argument names the function that applies one command.
/// The second names the starting state or the function that creates it.
/// If you name a command in the third argument, the spec also receives
/// a Boolean that tells it whether that command has occurred.
/// </remarks>
[<AttributeUsage(AttributeTargets.Method)>]
type StateMachineAttribute(transition: string, initial: string, observed: string | null) =
    inherit Attribute()
    new(transition, initial) = StateMachineAttribute(transition, initial, null)

/// <summary>Find a finite command history reaching a state that satisfies this Boolean predicate, including the initial state.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type ReachableAttribute(transition: string, initial: string) = inherit Attribute()

/// <summary>Strengthens a StateMachine proof with a checked state predicate.</summary>
/// <remarks>Name a pure function from state to bool in the same module.
/// The prover checks every named predicate initially and after each step.</remarks>
[<AttributeUsage(AttributeTargets.Method, AllowMultiple = true)>]
type InvariantAttribute(predicate: string) = inherit Attribute()

/// <summary>Checks a Boolean spec across all modeled interleavings of two to four workers.</summary>
/// <remarks>Use optional int or bool inputs, leading Prove.Assume calls and one
/// Prove.Concurrent or Prove.ConcurrentAsync call. Assumes sequential consistency.</remarks>
[<AttributeUsage(AttributeTargets.Method)>]
type ConcurrentProveAttribute() = inherit Attribute()

/// <summary>Expects a counterexample. To expect a skip, prefix the reason with <c>skipped:</c> and a space.</summary>
[<AttributeUsage(AttributeTargets.Method ||| AttributeTargets.Constructor)>]
type ProveFailsAttribute(reason: string | null) =
    inherit Attribute()
    new() = ProveFailsAttribute(null)
    /// <summary>Text the expected diagnostic must contain, or null to accept any counterexample.</summary>
    member _.Reason = reason

/// <summary>Requires separate storage for span and array inputs.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type SeparateInputsAttribute() = inherit Attribute()

/// <summary>Checks that no allowed input reaches an allocation.</summary>
[<AttributeUsage(AttributeTargets.Method ||| AttributeTargets.Constructor)>]
type NoAllocAttribute() = inherit Attribute()

/// <summary>Checks that no modeled exception escapes on any allowed input.</summary>
[<AttributeUsage(AttributeTargets.Method ||| AttributeTargets.Constructor)>]
type NoThrowAttribute() = inherit Attribute()

/// <summary>Checks that every allowed input throws exactly the specified exception type.</summary>
[<AttributeUsage(AttributeTargets.Method ||| AttributeTargets.Constructor)>]
type MustThrowAttribute(exceptionType: Type) = inherit Attribute()

/// <summary>Allows normal returns and the listed exact exception types. Repeat to allow more types.</summary>
[<AttributeUsage(AttributeTargets.Method ||| AttributeTargets.Constructor, AllowMultiple = true)>]
type ThrowsAttribute(exceptionType: Type) = inherit Attribute()

/// <summary>Check integer arithmetic for wraparound, even in unchecked builds.</summary>
[<AttributeUsage(AttributeTargets.Method ||| AttributeTargets.Constructor)>]
type NoOverflowAttribute() = inherit Attribute()

/// <summary>The same arguments give the same result even when mutable static fields, clock readings or generated values change.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type DeterministicAttribute() = inherit Attribute()

/// <summary>Assume a pure, total static function over string, bool, char, integer and enum values. Mark the helper or name it as "Module::function" on a Prove, ProveFails, StateMachine or Reachable spec. Proofs are conditional.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type OpaqueDeterministicAttribute(helper: string | null) =
    inherit Attribute()
    new() = OpaqueDeterministicAttribute(null)

/// <summary>Trust this function's Requires and Ensures for "Module::function" (include the namespace if present), with the receiver first for instance calls and the awaited result for tasks. The body only shows that the contract is possible. Proofs that use it are conditional.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type AssumeContractAttribute(target: string) =
    inherit Attribute()

/// <summary>Compare two pure integer functions in the same module or type.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type EquivalentToAttribute(reference: string) =
    inherit Attribute()
    member _.Reference = reference

/// <summary>Checks ownership transfers and borrows in this method and its direct helpers.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type CheckOwnershipAttribute() = inherit Attribute()

/// <summary>Requires every checked implementation to borrow its receiver for reading only.</summary>
[<AttributeUsage(AttributeTargets.Method, Inherited = false)>]
type BorrowedReceiverAttribute() = inherit Attribute()

/// <summary>Trusts one external overload to borrow its receiver for reading only. Makes the proof conditional.</summary>
[<AttributeUsage(AttributeTargets.Method, AllowMultiple = true, Inherited = false)>]
type AssumeBorrowedReceiverAttribute(declaringType: Type, methodName: string, [<ParamArray>] parameterTypes: Type[]) =
    inherit Attribute()
    member _.DeclaringType = declaringType
    member _.Method = methodName
    member _.ParameterTypes = parameterTypes

/// <summary>Moves ownership into a parameter, into an instance field or back to the caller.</summary>
[<AttributeUsage(AttributeTargets.Parameter ||| AttributeTargets.ReturnValue ||| AttributeTargets.Field)>]
type OwnedAttribute() = inherit Attribute()

/// <summary>Each queue or stack entry owns its mutable graph, disjoint from all other entries and the container.</summary>
[<AttributeUsage(AttributeTargets.Parameter)>]
type OwnedElementsAttribute() = inherit Attribute()

/// <summary>Lends exclusive write access. A by-reference object or array variable may be replaced and must hold a live owner on normal return.</summary>
[<AttributeUsage(AttributeTargets.Parameter)>]
type BorrowedMutAttribute() = inherit Attribute()

/// <summary>Lends read access to a reference or span for the call and any declared return borrow.</summary>
[<AttributeUsage(AttributeTargets.Parameter)>]
type BorrowedAttribute() = inherit Attribute()

/// <summary>Ties a shared reference or read-only span to the named input sources.</summary>
[<AttributeUsage(AttributeTargets.ReturnValue)>]
type BorrowedFromAttribute([<ParamArray>] sources: string[]) =
    inherit Attribute()
    member _.Sources = sources

/// <summary>Returns an exclusive loan from a named mutable input, its owned field or a slice of an array or span.</summary>
[<AttributeUsage(AttributeTargets.ReturnValue)>]
type BorrowedMutFromAttribute([<ParamArray>] sources: string[]) =
    inherit Attribute()
    member _.Sources = sources

/// <summary>Checks that references from a ZeroCSharp object scope stay within its lifetime.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type NoEscapeAttribute() = inherit Attribute()

/// <summary>All complete overlapping windows of a fixed width in a string.</summary>
[<Struct>]
type ProveTextWindows = struct end

/// <summary>All complete overlapping windows of a fixed width in an integer array.</summary>
[<Struct>]
type ProveIntWindows = struct end

/// <summary>One symbolic integer per window, ready for a minimum or maximum.</summary>
[<Struct>]
type ProveScores = struct end

/// <summary>Marks assumptions and proof obligations for DotNetProve. The concurrency markers throw at runtime.</summary>
[<AbstractClass; Sealed>]
type Prove =
    /// <summary>Choose each substring of the given positive width.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Windows(text: string, width: int) : ProveTextWindows =
        raise (NotSupportedException("Proof marker for Windows"))

    /// <summary>Choose each block of the given positive width before modifying the input.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Windows(values: int[], width: int) : ProveIntWindows =
        raise (NotSupportedException("Proof marker for Windows"))

    /// <summary>Count positions containing a member of the literal set in each window.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Count(windows: ProveTextWindows, letters: string) : ProveScores =
        raise (NotSupportedException("Proof marker for Count"))

    /// <summary>Sum the entries of each window. The verifier checks integer bounds.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Sum(windows: ProveIntWindows) : ProveScores =
        raise (NotSupportedException("Proof marker for Sum"))

    /// <summary>The greatest score attained by a complete window.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Max(scores: ProveScores) : int =
        raise (NotSupportedException("Proof marker for Max"))

    /// <summary>The least score attained by a complete window.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Min(scores: ProveScores) : int =
        raise (NotSupportedException("Proof marker for Min"))

    /// <summary>Require an acyclic chain along the named link.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Acyclic<'T when 'T : not struct>(head: 'T, link: string) : bool =
        raise (NotSupportedException("Proof marker for Acyclic"))

    /// <summary>Snapshot the node identities in traversal order.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Nodes<'T when 'T : not struct>(head: 'T) : seq<'T> =
        raise (NotSupportedException("Proof marker for Nodes"))

    /// <summary>An acyclic chain with these values from head to tail. Use only in a ProofProjection method.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ChainWithValues<'T when 'T : not struct>(values: int[], next: string, field: string) : 'T =
        raise (NotSupportedException("Proof marker for ChainWithValues"))

    /// <summary>A binary tree with these leaf values in left-to-right order. Use only in a ProofProjection method.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member TreeWithLeaves<'T when 'T : not struct>(values: int[], left: string, right: string, field: string) : 'T =
        raise (NotSupportedException("Proof marker for TreeWithLeaves"))

    /// <summary>Read a proof-only argument supplied after the projected arrays, in zero-based order.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Observation<'T>(slot: int) : 'T =
        raise (NotSupportedException("Proof marker for Observation"))

    /// <summary>Any input whose ascending copy has these values, including repeated entries. Use only in a ProofProjection method.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member BeforeSort(sorted: int[], index: int) : int[] =
        raise (NotSupportedException("Proof marker for BeforeSort"))

    /// <summary>Any ordering of two-column rows represented by the aligned arrays in ascending end order. Use only in a ProofProjection method.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member RowsByEnd(starts: int[], ends: int[], points: int[], groups: int[], index: int) : int[][] =
        raise (NotSupportedException("Proof marker for RowsByEnd"))

    /// <summary>Compare the array with the signed integer field of every node in traversal order.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member SameValues<'T when 'T : not struct>(head: 'T, field: string, values: int[]) : bool =
        raise (NotSupportedException("Proof marker for SameValues"))

    /// <summary>Check both node identity and order.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member SameNodes<'T when 'T : not struct>(head: 'T, expected: seq<'T>) : bool =
        raise (NotSupportedException("Proof marker for SameNodes"))

    /// <summary>Require a binary tree with no shared or cyclic subtrees.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member IsTree<'T when 'T : not struct>(root: 'T, left: string, right: string) : bool =
        raise (NotSupportedException("Proof marker for IsTree"))

    /// <summary>Require a strictly increasing in-order traversal.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member StrictlyIncreasingInOrder<'T when 'T : not struct>(root: 'T, key: string) : bool =
        raise (NotSupportedException("Proof marker for StrictlyIncreasingInOrder"))

    /// <summary>Number of nodes on a longest root-to-leaf path, or zero for an empty binary tree.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member TreeHeight<'T when 'T : not struct>(root: 'T) : int64 =
        raise (NotSupportedException("Proof marker for TreeHeight"))

    /// <summary>Valid nested decimal repetitions of lowercase text within the encoded length, positive count and output bounds.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member EncodedText(text: string, maxLength: int, maxRepeat: int, maxOutput: int) : bool =
        raise (NotSupportedException("Proof marker for EncodedText"))

    /// <summary>Each literal contributes itself and each k[body] contributes k copies of the recursively decoded body.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member DecodedText(text: string, result: string) : bool =
        raise (NotSupportedException("Proof marker for DecodedText"))

    /// <summary>A string of zero to four digits from 2 through 9.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member KeypadDigits(digits: string) : bool =
        raise (NotSupportedException("Proof marker for KeypadDigits"))

    /// <summary>Exactly the keypad spellings in lexicographic order, with no words for empty input.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member KeypadWords(digits: string, words: System.Collections.Generic.IList<string>) : bool =
        raise (NotSupportedException("Proof marker for KeypadWords"))

    /// <summary>A size from 2 through 9 and a target from 1 through 60.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member DigitSumInput(k: int, n: int) : bool =
        raise (NotSupportedException("Proof marker for DigitSumInput"))

    /// <summary>Every increasing k-subset of digits 1 through 9 with sum n exactly once, in independent rows.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member DigitSubsets(k: int, n: int, rows: System.Collections.Generic.IList<System.Collections.Generic.IList<int>>) : bool =
        raise (NotSupportedException("Proof marker for DigitSubsets"))

    /// <summary>A nonempty seating of at most maxLength characters, each R or D.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member TwoPartySeats(seats: string, maxLength: int) : bool =
        raise (NotSupportedException("Proof marker for TwoPartySeats"))

    /// <summary>Radiant or Dire under optimal play. Each turn bans one opponent and returns after the remaining live turns.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member OptimalParty(seats: string, result: string) : bool =
        raise (NotSupportedException("Proof marker for OptimalParty"))

    /// <summary>Equal nonempty arrays of bounded nonnegative values and a selection size from one through their length.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ScoredPairs(values: int[], weights: int[], k: int, maxLength: int, maxValue: int) : bool =
        raise (NotSupportedException("Proof marker for ScoredPairs"))

    /// <summary>Maximize the selected sum times the least selected weight over all k indices.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member MaximumScore(values: int[], weights: int[], k: int, result: int64) : bool =
        raise (NotSupportedException("Proof marker for MaximumScore"))

    /// <summary>Positive bounded worker costs with a legal hiring count and window width from one through the array length.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member HiringWindow(costs: int[], k: int, candidates: int, maxLength: int, maxCost: int) : bool =
        raise (NotSupportedException("Proof marker for HiringWindow"))

    /// <summary>Sum k hires from the first or last candidates remaining, minimizing cost then original index.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member HiringCost(costs: int[], k: int, candidates: int, result: int64) : bool =
        raise (NotSupportedException("Proof marker for HiringCost"))

    /// <summary>Nonempty bounded array of non-null strings and a nonempty bounded search word.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ProductSearch(products: string[], word: string, maxProducts: int, maxWordLength: int) : bool =
        raise (NotSupportedException("Proof marker for ProductSearch"))

    /// <summary>Return the first three ordinal matches, or all if fewer, for every nonempty prefix of the word.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member PrefixSuggestions(products: string[], word: string, result: System.Collections.Generic.IList<System.Collections.Generic.IList<string>>) : bool =
        raise (NotSupportedException("Proof marker for PrefixSuggestions"))

    /// <summary>At most maxLength nonzero signed entries, each of absolute value at most maxMagnitude.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member SignedLine(items: int[], maxLength: int, maxMagnitude: int) : bool =
        raise (NotSupportedException("Proof marker for SignedLine"))

    /// <summary>Ordered survivors after all adjacent positive-negative collisions. Only the larger magnitude survives a collision. Equal magnitudes destroy both.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member CollisionSurvivors(items: int[], result: int[]) : bool =
        raise (NotSupportedException("Proof marker for CollisionSurvivors"))

    /// <summary>Nonempty rectangular grid of '.' and '+' with a two-index entrance on an open cell.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Maze(grid: char[][], entrance: int[], maxRows: int, maxColumns: int) : bool =
        raise (NotSupportedException("Proof marker for Maze"))

    /// <summary>Fewest orthogonal steps on open cells to a different boundary cell, or -1 if unreachable.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member NearestBoundary(grid: char[][], entrance: int[]) : int =
        raise (NotSupportedException("Proof marker for NearestBoundary"))

    /// <summary>Nonempty rectangular grid of distinct row arrays with obstacles (0), targets (1) and sources (2).</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member SourceGrid(grid: int[][], maxRows: int, maxColumns: int) : bool =
        raise (NotSupportedException("Proof marker for SourceGrid"))

    /// <summary>Maximum distance to a nearest source across targets, zero for no targets and -1 for unreachable targets.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member CoverTime(grid: int[][]) : int =
        raise (NotSupportedException("Proof marker for CoverTime"))

    /// <summary>Pairs of vertex indices orienting a tree on one to maxVertices vertices.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member OrientedTree(vertices: int, edges: int[][], maxVertices: int) : bool =
        raise (NotSupportedException("Proof marker for OrientedTree"))

    /// <summary>Minimum number of edge reversals allowing all vertices to reach the root.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ReversalsToRoot(vertices: int, edges: int[][], root: int) : int =
        raise (NotSupportedException("Proof marker for ReversalsToRoot"))

    /// <summary>One to twenty consistent equations with finite positive values at most twenty, and one to twenty queries. Each pair contains two nonnull names.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member RatioNetwork(edges: System.Collections.Generic.IList<System.Collections.Generic.IList<string>>, values: double[], queries: System.Collections.Generic.IList<System.Collections.Generic.IList<string>>) : bool =
        raise (NotSupportedException("Proof marker for RatioNetwork"))

    /// <summary>Nearest binary64 ratio for each query, or -1 for a missing name or a disconnected pair.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member RatioAnswers(edges: System.Collections.Generic.IList<System.Collections.Generic.IList<string>>, values: double[], queries: System.Collections.Generic.IList<System.Collections.Generic.IList<string>>, answers: double[]) : bool =
        raise (NotSupportedException("Proof marker for RatioAnswers"))

    /// <summary>One to maxVertices stable lists, indexed from zero, containing only valid vertex indices.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member AdjacencyLists(edges: System.Collections.Generic.IList<System.Collections.Generic.IList<int>>, maxVertices: int) : bool =
        raise (NotSupportedException("Proof marker for AdjacencyLists"))

    /// <summary>Every vertex is reachable by a directed path from source, including paths of length zero.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ReachesAll(edges: System.Collections.Generic.IList<System.Collections.Generic.IList<int>>, source: int) : bool =
        raise (NotSupportedException("Proof marker for ReachesAll"))

    /// <summary>A symmetric square zero-one matrix with one to maxVertices rows. Self-loops are optional.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member UndirectedMatrix(edges: int[][], maxVertices: int) : bool =
        raise (NotSupportedException("Proof marker for UndirectedMatrix"))

    /// <summary>Number of connected components, including isolated vertices, in an undirected graph.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ComponentCount(edges: int[][]) : int =
        raise (NotSupportedException("Proof marker for ComponentCount"))

    /// <summary>Count the nodes whose chosen field equals the maximum on the path from the root.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member PathMaximumCount<'T when 'T : not struct>(root: 'T, field: string) : int64 =
        raise (NotSupportedException("Proof marker for PathMaximumCount"))

    /// <summary>Number of edges in a longest path alternating left and right, starting anywhere.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member LongestAlternatingPath<'T when 'T : not struct>(root: 'T) : int64 =
        raise (NotSupportedException("Proof marker for LongestAlternatingPath"))

    /// <summary>A nonempty tree whose selected Int32 field lies between minus bound and bound, inclusive.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member NonemptyTreeValues<'T when 'T : not struct>(root: 'T, field: string, bound: int) : bool =
        raise (NotSupportedException("Proof marker for NonemptyTreeValues"))

    /// <summary>One selected value per level, top to bottom, taken from its rightmost node.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member RightmostValues<'T when 'T : not struct>(root: 'T, field: string, values: System.Collections.Generic.IList<int>) : bool =
        raise (NotSupportedException("Proof marker for RightmostValues"))

    /// <summary>First one-based level with the largest sum of the selected field.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member FirstMaximumLevel<'T when 'T : not struct>(root: 'T, field: string) : int =
        raise (NotSupportedException("Proof marker for FirstMaximumLevel"))

    /// <summary>Two distinct nonnull node identities both reachable from the root.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member DistinctTreeMembers<'T when 'T : not struct>(root: 'T, p: 'T, q: 'T) : bool =
        raise (NotSupportedException("Proof marker for DistinctTreeMembers"))

    /// <summary>The deepest node whose subtree contains both target identities, including itself.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member IsLowestCommonAncestor<'T when 'T : not struct>(root: 'T, p: 'T, q: 'T, result: 'T) : bool =
        raise (NotSupportedException("Proof marker for IsLowestCommonAncestor"))

    /// <summary>Count nonempty contiguous downward paths whose selected fields sum to target.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member DownwardPathCount<'T when 'T : not struct>(root: 'T, field: string, target: int) : int =
        raise (NotSupportedException("Proof marker for DownwardPathCount"))

    /// <summary>Number of nodes reachable through the links selected by IsTree.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member TreeSize<'T when 'T : not struct>(root: 'T) : int64 =
        raise (NotSupportedException("Proof marker for TreeSize"))

    /// <summary>Compare the array with the integer field of each leaf, left to right.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member SameLeafValues<'T when 'T : not struct>(root: 'T, field: string, values: int[]) : bool =
        raise (NotSupportedException("Proof marker for SameLeafValues"))

    /// <summary>Snapshot the integer keys of a tree.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member TreeKeys<'T when 'T : not struct>(root: 'T, key: string) : Collections.Generic.HashSet<int> =
        raise (NotSupportedException("Proof marker for TreeKeys"))

    /// <summary>Check insertion, membership and prefix queries against a set of words.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member PrefixSet<'T when 'T : (new : unit -> 'T)>(insert: string, contains: string, startsWith: string, first: char, last: char, maxLength: int) : unit =
        raise (NotSupportedException("Proof marker for PrefixSet"))

    /// <summary>Declares a named decision table row. Exactly one row must match each input.</summary>
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    static member Rule(name: string, matches: bool) = ()

    // Proof markers only. Never run the workers as a sequential fallback.
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Concurrent(first: Func<'T>, second: Func<'U>) : struct ('T * 'U) =
        raise (NotSupportedException("Prove.Concurrent is a proof marker"))

    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Concurrent(first: Action, second: Action) : unit =
        raise (NotSupportedException("Prove.Concurrent is a proof marker"))

    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Concurrent(first: Func<'T>, second: Func<'U>, third: Func<'V>) : struct ('T * 'U * 'V) =
        raise (NotSupportedException("Prove.Concurrent is a proof marker"))

    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Concurrent(first: Action, second: Action, third: Action) : unit =
        raise (NotSupportedException("Prove.Concurrent is a proof marker"))

    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Concurrent(first: Func<'T>, second: Func<'U>, third: Func<'V>, fourth: Func<'W>) : struct ('T * 'U * 'V * 'W) =
        raise (NotSupportedException("Prove.Concurrent is a proof marker"))

    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Concurrent(first: Action, second: Action, third: Action, fourth: Action) : unit =
        raise (NotSupportedException("Prove.Concurrent is a proof marker"))

    // The proof joins the tasks and returns their results in argument order.
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ConcurrentAsync(first: Func<Task<'T>>, second: Func<Task<'U>>) : struct ('T * 'U) =
        raise (NotSupportedException("Prove.ConcurrentAsync is a proof marker"))

    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ConcurrentAsync(first: Func<Task>, second: Func<Task>) : unit =
        raise (NotSupportedException("Prove.ConcurrentAsync is a proof marker"))

    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ConcurrentAsync(first: Func<Task<'T>>, second: Func<Task<'U>>, third: Func<Task<'V>>) : struct ('T * 'U * 'V) =
        raise (NotSupportedException("Prove.ConcurrentAsync is a proof marker"))

    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ConcurrentAsync(first: Func<Task>, second: Func<Task>, third: Func<Task>) : unit =
        raise (NotSupportedException("Prove.ConcurrentAsync is a proof marker"))

    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ConcurrentAsync(first: Func<Task<'T>>, second: Func<Task<'U>>, third: Func<Task<'V>>, fourth: Func<Task<'W>>) : struct ('T * 'U * 'V * 'W) =
        raise (NotSupportedException("Prove.ConcurrentAsync is a proof marker"))

    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ConcurrentAsync(first: Func<Task>, second: Func<Task>, third: Func<Task>, fourth: Func<Task>) : unit =
        raise (NotSupportedException("Prove.ConcurrentAsync is a proof marker"))

    /// <summary>DotNetProve considers only paths where this condition is true.</summary>
    /// <remarks>If the assumption appears in the contract block, callers must establish it.
    /// In a helper it is taken on trust and proofs that need it are conditional.</remarks>
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    static member Assume(c: bool) = ()

    /// <summary>Checks that result contains exactly the matching elements of source, in order, including repetitions.</summary>
    /// <remarks>Use a pure predicate. The check also runs as ordinary F# outside the prover.</remarks>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member IsFilterOf(source: 'T list, result: 'T list, predicate: 'T -> bool) : bool =
        List.filter predicate source = result

    /// <summary>Checks that every occurrence in required appears in result in the same order, allowing extra elements.</summary>
    /// <remarks>Uses structural equality. Filters of the same input can be compared at any supported length.</remarks>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member IsSubsequenceOf(required: 'T list, result: 'T list) : bool =
        if obj.ReferenceEquals(required, null) then nullArg "required"
        if obj.ReferenceEquals(result, null) then nullArg "result"
        let rec matches remaining available =
            match remaining, available with
            | [], _ -> true
            | _, [] -> false
            | x :: xs, y :: ys -> matches (if x = y then xs else remaining) ys
        matches required result

    /// <summary>Checks that the groups contain each source reference as often as it occurs in the source.</summary>
    /// <remarks>Ignores order. Null elements count as references. A null list or a null group returns false.</remarks>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member SameReferencesInGroups<'T when 'T : not struct>(source: 'T list, groups: 'T list list) : bool =
        if obj.ReferenceEquals(source, null) || obj.ReferenceEquals(groups, null) then false else
        let counts = System.Collections.Generic.Dictionary<obj, int>(HashIdentity.Reference)
        let missing = obj()
        let key (item: 'T) = if obj.ReferenceEquals(item, null) then missing else nonNull (box item)
        for item in source do
            let k = key item
            match counts.TryGetValue(k) with
            | true, n -> counts[k] <- n + 1
            | _ -> counts[k] <- 1
        let mutable valid = true
        for row in groups do
            if obj.ReferenceEquals(row, null) then valid <- false else
            for item in row do
                let k = key item
                match counts.TryGetValue(k) with
                | true, 1 -> counts.Remove(k) |> ignore
                | true, n -> counts[k] <- n - 1
                | _ -> valid <- false
        valid && counts.Count = 0

    /// <summary>Gives a termination measure for recursion or a loop.</summary>
    /// <remarks>
    /// Use a nonnegative value that strictly decreases on each recursive call or return to the loop test.
    /// </remarks>
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    static member Decreases(measure: int64) = ()

    /// <summary>Allows a method or loop to write to a range of array elements.</summary>
    /// <remarks>
    /// The range includes <c>fromInclusive</c> and excludes <c>toExclusive</c>.
    /// Equal bounds permit no writes. Define <c>CONTRACTS_FULL</c> to retain this call.
    /// </remarks>
    [<System.Diagnostics.Conditional("CONTRACTS_FULL"); MethodImpl(MethodImplOptions.NoInlining)>]
    static member Modifies(array: 'T[], fromInclusive: int, toExclusive: int) = ()

    /// <summary>Each byte value must occur just as often in the array after the call as before it.</summary>
    /// <remarks>
    /// The check covers the whole array. Define <c>CONTRACTS_FULL</c> to retain this call.
    /// </remarks>
    [<System.Diagnostics.Conditional("CONTRACTS_FULL"); MethodImpl(MethodImplOptions.NoInlining)>]
    static member EnsuresPermutation(a: byte[]) = ()

    /// <summary>States a condition that the prover checks at the loop head.</summary>
    /// <remarks>
    /// Put invariants first in the loop body, followed by <c>Prove.Decreases</c>.
    /// For a pre-test loop, include the final test. For a range compiled with a separate
    /// empty-range check and final equality test, the condition holds at each body entry.
    /// </remarks>
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    static member Invariant(condition: bool) = ()

/// <summary>Requires the supplied dictionary or set to use the default key comparer.</summary>
[<AttributeUsage(AttributeTargets.Parameter)>]
type DefaultComparerAttribute() = inherit Attribute()
