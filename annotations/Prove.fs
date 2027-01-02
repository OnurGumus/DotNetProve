// The marks dotnet-prove looks for, by name: copy this file first in the
// compile order of the project that holds your F# specs. In
// the global namespace: Prove.Assume is found as "Prove::Assume", so Prove
// can't be nested in a module.
namespace DotNetProve

/// <summary>Facts accepted by an assembly trust rule. Opaque helpers require all three guarantees.</summary>
[<System.Flags>]
type Contracts =
    | BorrowedReceiver = 1
    | AssumeContract = 2
    | Pure = 4
    | Deterministic = 8
    | NoThrow = 16
    | NoAlloc = 32
    | OpaqueDeterministic = 28
    /// Trust effects and declared contracts at calls. Undeclared results remain unknown.
    | All = 64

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

/// <summary>Check a state predicate or (before, command, action, after) rule over all finite histories.
/// The named functions decide(command, state) and fold(event, state) handle PersistEvent and DeferEvent.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type AggregateAttribute(decide: string, fold: string, initial: string) = inherit Attribute()

/// <summary>Find a finite command history reaching a state that satisfies this Boolean predicate, including the initial state.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type ReachableAttribute(transition: string, initial: string) = inherit Attribute()

/// <summary>Strengthens a StateMachine or Aggregate proof with a checked state predicate.</summary>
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
type AssumeContractAttribute(target: string, forSpec: string | null) =
    inherit Attribute()
    /// Use the contract as the default. Supply a second argument to override it in one named spec, including calls through helpers.
    new(target: string) = AssumeContractAttribute(target, null)

/// <summary>A trusted witness enabled only by Prove.UseContract in the function being checked.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type ContractModelAttribute(target: string) = inherit Attribute()

/// <summary>Execute this model symbolically in one named proof, or select it locally with Prove.UseContract.</summary>
[<AttributeUsage(AttributeTargets.Method)>]
type StatefulModelAttribute(target: string, forSpec: string | null) =
    inherit Attribute()
    new(target: string) = StatefulModelAttribute(target, null)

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

/// <summary>Accepts the explicit receiver, value or opaque assumptions declared on this method.</summary>
[<AttributeUsage(AttributeTargets.Method, Inherited = false)>]
type TrustedAttribute() = inherit Attribute()

/// <summary>Accepts a read-only receiver for one overload or all supported instance methods on the type.</summary>
[<AttributeUsage(AttributeTargets.Assembly, AllowMultiple = true)>]
type TrustBorrowedReceiverAttribute(declaringType: Type, methodName: string, [<ParamArray>] parameterTypes: Type[]) =
    inherit Attribute()
    new(declaringType: Type) = TrustBorrowedReceiverAttribute(declaringType, "", [||])

/// <summary>Accepts a read-only receiver for supported property getters declared by the type.</summary>
[<AttributeUsage(AttributeTargets.Assembly, AllowMultiple = true)>]
type TrustBorrowedGettersAttribute(declaringType: Type) =
    inherit Attribute()
    member _.DeclaringType = declaringType

/// <summary>Accepts the selected facts on the declaring type for proofs in this assembly.</summary>
[<AttributeUsage(AttributeTargets.Assembly, AllowMultiple = true)>]
type TrustAttribute(declaringType: Type, contracts: DotNetProve.Contracts) =
    inherit Attribute()
    member _.DeclaringType = declaringType
    member _.Contracts = contracts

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

/// <summary>A proof-only choice of distinct array positions.</summary>
[<Struct>]
type ProveSubset = struct end

/// <summary>One symbolic integer per window, ready for a minimum or maximum.</summary>
[<Struct>]
type ProveScores = struct end

/// <summary>Depth-first traversal in the child order declared by IsTree.</summary>
type TreeOrder =
    | PreOrder = 0
    | Leaves = 1

/// <summary>Whether the left endpoint is included. The right endpoint is always included.</summary>
type IntervalBounds =
    | OpenClosed = 0
    | Closed = 1

/// <summary>How positions in a grid are connected.</summary>
type Adjacency =
    | Orthogonal = 0
    | EightWay = 1

/// <summary>A snapshot of positions in one grid.</summary>
[<Sealed>]
type CellSet internal () = class end

/// <summary>Marks assumptions and proof obligations for DotNetProve. The concurrency markers throw at runtime.</summary>
[<AbstractClass; Sealed; Extension>]
type Prove =
    /// <summary>Ordinary pairs with consistent positive binary64 weights and bounded edge and query counts.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ConsistentWeights(edges: System.Collections.Generic.IList<System.Collections.Generic.IList<string>>, weights: double[], queries: System.Collections.Generic.IList<System.Collections.Generic.IList<string>>,
                                    maxEdges: int, maxQueries: int, maxWeight: int) : bool =
        raise (NotSupportedException("Proof marker for ConsistentWeights"))

    /// <summary>Round the exact product along a path once. Missing or disconnected endpoints give -1.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member RelativeWeights(edges: System.Collections.Generic.IList<System.Collections.Generic.IList<string>>, weights: double[], queries: System.Collections.Generic.IList<System.Collections.Generic.IList<string>>) : double[] =
        raise (NotSupportedException("Proof marker for RelativeWeights"))

    /// <summary>Check a balanced stack fold and evaluate its compiled transition at an arbitrary step.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member FrameStep<'T>(text: string, count: int, parent: string, times: int, token: char,
                                methodName: string, maximumLength: int, opening: char, closing: char) : string * int =
        raise (NotSupportedException("Proof marker for FrameStep"))

    /// <summary>Range over the inclusive integer interval in a finite Boolean proof.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member EachInt(minimum: int, maximum: int) : int =
        raise (NotSupportedException("Proof marker for EachInt"))

    /// <summary>Range over all strings on an alphabet between two inclusive lengths.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member EachString(alphabet: string, minimum: int, maximum: int) : string =
        raise (NotSupportedException("Proof marker for EachString"))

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

    /// <summary>Nonempty rectangular grid within the two positive dimension limits.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Rectangular(grid: char[][], maxRows: int, maxColumns: int) : bool =
        raise (NotSupportedException("Proof marker for Rectangular"))

    /// <summary>Nonempty rectangular grid within the two positive dimension limits.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Rectangular(grid: int[][], maxRows: int, maxColumns: int) : bool =
        raise (NotSupportedException("Proof marker for Rectangular"))

    /// <summary>No two row positions refer to the same array.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member DisjointRows(grid: int[][]) : bool =
        raise (NotSupportedException("Proof marker for DisjointRows"))

    /// <summary>An in-bounds row and column pair holding the given value.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member IsCell(grid: char[][], position: int[], value: char) : bool =
        raise (NotSupportedException("Proof marker for IsCell"))

    /// <summary>Select one position by its row and column.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Cell(grid: char[][], position: int[]) : CellSet =
        raise (NotSupportedException("Proof marker for Cell"))

    /// <summary>Select all positions on the outer boundary.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Boundary(grid: char[][]) : CellSet =
        raise (NotSupportedException("Proof marker for Boundary"))

    /// <summary>Select every position with the given value.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Cells(grid: int[][], value: int) : CellSet =
        raise (NotSupportedException("Proof marker for Cells"))

    /// <summary>Shortest distance to each target in row order, starting at any source and entering only passable cells. Unreachable targets give -1.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Distances(sources: CellSet, passable: CellSet, targets: CellSet, adjacency: Adjacency) : int[] =
        raise (NotSupportedException("Proof marker for Distances"))

    /// <summary>Select every position with the given value.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Cells(grid: char[][], value: char) : CellSet =
        raise (NotSupportedException("Proof marker for Cells"))

    /// <summary>Sum the minima removed one at a time, breaking ties by position.
    /// Eligibility receives the numbers of remaining entries before and after an entry.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member SumOfRemovedMinima(values: int[], count: int, eligible: Func<int, int, bool>) : int64 =
        raise (NotSupportedException("Proof marker for repeated selection"))

    /// <summary>Largest score attained by choosing count distinct positions from [0, length).
    /// The choice must be nonempty and fit the range.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member MaxOverSubsets(length: int, count: int, score: Func<ProveSubset, int64>) : int64 =
        raise (NotSupportedException("Proof marker for subset scores"))

    /// <summary>Sum the entries at the chosen positions.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Sum(values: int[], choice: ProveSubset) : int64 =
        raise (NotSupportedException("Proof marker for a subset sum"))

    /// <summary>Least entry at the chosen positions.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Min(values: int[], choice: ProveSubset) : int =
        raise (NotSupportedException("Proof marker for a subset minimum"))

    /// <summary>Sum the largest min(length, count) entries of the first length Int32s.
    /// Count equal entries separately. A nonpositive count gives zero.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member SumLargest(values: int[], length: int, count: int) : int64 =
        raise (NotSupportedException("Proof marker for SumLargest"))

    /// <summary>Zero-based position in ascending order, breaking ties by original index.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member SortedIndex(values: int[], index: int) : int =
        raise (NotSupportedException("Proof marker for SortedIndex"))

    /// <summary>One to maxCount rows, each a pair of integer endpoints with start strictly below end.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Intervals(ranges: int[][], maxCount: int) : bool =
        raise (NotSupportedException("Proof marker for Intervals"))

    /// <summary>There are count pairwise disjoint intervals and count points that together meet every interval.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member PackingAndCover(ranges: int[][], bounds: IntervalBounds, count: int) : bool =
        raise (NotSupportedException("Proof marker for PackingAndCover"))

    /// <summary>Nonempty stable lists with at most maxVertices rows and valid zero-based destinations.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member IsAdjacencyList(graph: Collections.Generic.IList<Collections.Generic.IList<int>>, maxVertices: int) : bool =
        raise (NotSupportedException("Proof marker for IsAdjacencyList"))

    /// <summary>Nonempty square symmetric matrix of zeros and ones with at most maxVertices rows.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member IsUndirectedMatrix(graph: int[][], maxVertices: int) : bool =
        raise (NotSupportedException("Proof marker for IsUndirectedMatrix"))

    /// <summary>Vertices reachable by directed paths, including the source itself.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ReachableFrom(graph: Collections.Generic.IList<Collections.Generic.IList<int>>, source: int) : Collections.Generic.HashSet<int> =
        raise (NotSupportedException("Proof marker for ReachableFrom"))

    /// <summary>Number of connected components of an undirected adjacency matrix.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ComponentCount(graph: int[][]) : int =
        raise (NotSupportedException("Proof marker for ComponentCount"))

    /// <summary>Pairs of vertices form a tree on 0..n-1 ignoring edge direction, with 1 &lt;= n &lt;= limit.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member IsTree(n: int, edges: int[][], limit: int) : bool =
        raise (NotSupportedException("Proof marker for a tree edge list"))

    /// <summary>Parent of each vertex in the undirected tree, with -1 at the root.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member TreeParents(n: int, edges: int[][], root: int) : int[] =
        raise (NotSupportedException("Proof marker for tree parents"))

    /// <summary>Visit each node after its children in the order declared by IsTree.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member PostOrder<'T when 'T : not struct>(root: 'T) : seq<'T> =
        raise (NotSupportedException("Proof marker for postorder traversal"))

    /// <summary>Snapshot Int32 keys in traversal order, preserving duplicates.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member TreeValues<'T when 'T : not struct>(root: 'T, key: string, order: TreeOrder) : int[] =
        raise (NotSupportedException("Proof marker for tree values"))

    /// <summary>Snapshot integer values by depth, in the child order declared by IsTree.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member TreeLevels<'T when 'T : not struct>(root: 'T, key: string) : int[][] =
        raise (NotSupportedException("Proof marker for tree levels"))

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

    /// <summary>After Requires and Ensures, select a ContractModel witness by name for this implementation.</summary>
    [<System.Diagnostics.Conditional("CONTRACTS_FULL"); MethodImpl(MethodImplOptions.NoInlining)>]
    static member UseContract(witness: string) = ()

    /// <summary>Read an integer from a proof-local store. Unwritten keys have value zero.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ModelRead(store: string, key: int) : int = raise (NotSupportedException("Only in a StatefulModel"))

    /// <summary>Update a proof-local store from a StatefulModel.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ModelWrite(store: string, key: int, value: int) : unit = raise (NotSupportedException("Only in a StatefulModel"))

    /// <summary>Check the number of calls to Type::Method so far on this path.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member CalledExactly(target: string, count: int) = ()
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member CalledExactlyOnce(target: string) = ()
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member NeverCalled(target: string) = ()

    /// <summary>Both targets must have been called, and all calls to first must precede all calls to second.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member CalledBefore(first: string, second: string) = ()

    /// <summary>Calls so far to the listed methods must match this nonempty sequence exactly, including repetitions.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member CalledInSequence([<ParamArray>] targets: string[]) = ()

    /// <summary>Match this invocation's exact arguments at its position in CalledInSequence.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Call(target: string) = target
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Call(target: string, arg1: 'T1) = target
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Call(target: string, arg1: 'T1, arg2: 'T2) = target
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Call(target: string, arg1: 'T1, arg2: 'T2, arg3: 'T3) = target
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Call(target: string, arg1: 'T1, arg2: 'T2, arg3: 'T3, arg4: 'T4) = target

    /// <summary>Supply a reusable proof-only response for a matching call.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Setup(response: string) : unit = raise (NotSupportedException())
    /// <summary>Supply ordered responses. Each step must be consumed exactly once.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member SetupSequence([<ParamArray>] responses: string[]) : unit = raise (NotSupportedException())
    [<Extension; Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Returns(call: string, value: 'T) = call
    [<Extension; Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Returns(call: string, predicate: Func<'T, bool>) = call
    /// <summary>Compute each response from the actual arguments in declaration order.</summary>
    [<Extension; Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Returns(call: string, response: Func<'T1, 'TResult>) = call
    [<Extension; Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Returns(call: string, response: Func<'T1, 'T2, 'TResult>) = call
    [<Extension; Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Returns(call: string, response: Func<'T1, 'T2, 'T3, 'TResult>) = call
    [<Extension; Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Returns(call: string, response: Func<'T1, 'T2, 'T3, 'T4, 'TResult>) = call
    [<Extension; Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Throws<'T when 'T :> Exception>(call: string) = call
    /// <summary>Throw when the actual arguments satisfy the condition. Follow with Returns for other calls.</summary>
    [<Extension; Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ThrowsWhen<'TException when 'TException :> Exception>(call: string, condition: Func<int, bool>) = call
    [<Extension; Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ThrowsWhen<'TException when 'TException :> Exception>(call: string, condition: Func<int, int, bool>) = call
    [<Extension; Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ThrowsWhen<'TException when 'TException :> Exception>(call: string, condition: Func<int, int, int, bool>) = call
    [<Extension; Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ThrowsWhen<'TException when 'TException :> Exception>(call: string, condition: Func<int, int, int, int, bool>) = call
    [<Extension; Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ThrowsWhen<'TException, 'T1 when 'TException :> Exception>(call: string, condition: Func<'T1, bool>) = call
    [<Extension; Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ThrowsWhen<'TException, 'T1, 'T2 when 'TException :> Exception>(call: string, condition: Func<'T1, 'T2, bool>) = call
    [<Extension; Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ThrowsWhen<'TException, 'T1, 'T2, 'T3 when 'TException :> Exception>(call: string, condition: Func<'T1, 'T2, 'T3, bool>) = call
    [<Extension; Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member ThrowsWhen<'TException, 'T1, 'T2, 'T3, 'T4 when 'TException :> Exception>(call: string, condition: Func<'T1, 'T2, 'T3, 'T4, bool>) = call
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Any<'T>() = Unchecked.defaultof<'T>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Between(low: int, high: int) = low
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member Matching<'T>(predicate: Func<'T, bool>) = Unchecked.defaultof<'T>

    /// <summary>At least one call so far must match all the expected arguments.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member CalledWith(target: string, arg1: 'T1) = ()
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member CalledWith(target: string, arg1: 'T1, arg2: 'T2) = ()
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member CalledWith(target: string, arg1: 'T1, arg2: 'T2, arg3: 'T3) = ()
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member CalledWith(target: string, arg1: 'T1, arg2: 'T2, arg3: 'T3, arg4: 'T4) = ()

    /// <summary>At least one call must have occurred and every call so far must match all the expected arguments.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member AlwaysCalledWith(target: string, arg1: 'T1) = ()
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member AlwaysCalledWith(target: string, arg1: 'T1, arg2: 'T2) = ()
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member AlwaysCalledWith(target: string, arg1: 'T1, arg2: 'T2, arg3: 'T3) = ()
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member AlwaysCalledWith(target: string, arg1: 'T1, arg2: 'T2, arg3: 'T3, arg4: 'T4) = ()

    /// <summary>No call so far may match all the expected arguments.</summary>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member NeverCalledWith(target: string, arg1: 'T1) = ()
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member NeverCalledWith(target: string, arg1: 'T1, arg2: 'T2) = ()
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member NeverCalledWith(target: string, arg1: 'T1, arg2: 'T2, arg3: 'T3) = ()
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member NeverCalledWith(target: string, arg1: 'T1, arg2: 'T2, arg3: 'T3, arg4: 'T4) = ()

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

    /// <summary>Declare an empty write range, equivalent to Modifies(array, 0, 0).
    /// Other declared ranges still permit writes. Define CONTRACTS_FULL to keep this call.</summary>
    /// <remarks>Proof-only marker. An older prover that inlines the body must fail rather
    /// than silently treating the write restriction as an empty helper.</remarks>
    [<System.Diagnostics.Conditional("CONTRACTS_FULL"); MethodImpl(MethodImplOptions.NoInlining)>]
    static member ReadOnly(array: 'T[]) : unit =
        raise (NotSupportedException("Prove.ReadOnly requires a prover that supports read-only frames"))

    /// <summary>Entry k sums the first k values, including the empty prefix at zero.</summary>
    /// <remarks>Ordinary checked code. Call before the scan and keep both arrays unchanged.</remarks>
    [<Impure; MethodImpl(MethodImplOptions.NoInlining)>]
    static member PrefixSums(values: int[]) =
        let sums = Array.zeroCreate<int> (Checked.(+) values.Length 1)
        let mutable i = 0
        while i < values.Length do
            sums[i + 1] <- Checked.(+) sums[i] values[i]
            i <- i + 1
        sums

    /// <summary>Check the inclusive length bounds of an integer array.</summary>
    [<Impure>]
    static member LengthBetween(values: int[], minimum: int, maximum: int) =
        minimum <= values.Length && values.Length <= maximum

    /// <summary>Check inclusive bounds on every element. An empty array satisfies the predicate.</summary>
    [<Impure>]
    static member AllBetween(values: int[], minimum: int, maximum: int) =
        System.Diagnostics.Contracts.Contract.ForAll(0, values.Length, fun i -> minimum <= values[i] && values[i] <= maximum)

    /// <summary>Each byte value must occur just as often in the array after the call as before it.</summary>
    /// <remarks>
    /// The check covers the whole array. Define <c>CONTRACTS_FULL</c> to retain this call.
    /// </remarks>
    [<System.Diagnostics.Conditional("CONTRACTS_FULL"); MethodImpl(MethodImplOptions.NoInlining)>]
    static member EnsuresPermutation(a: byte[]) = ()

    /// <summary>States a condition that the prover checks at the loop head.</summary>
    /// <remarks>
    /// Put invariants first in the loop body. In a checked task while loop, use local
    /// values and a read-only test. No termination measure is needed for that check.
    /// In a synchronous loop, follow the invariants with <c>Prove.Decreases</c>.
    /// For a pre-test loop, include the final test. For a range compiled with a separate
    /// empty-range check and final equality test, the condition holds at each body entry.
    /// </remarks>
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    static member Invariant(condition: bool) = ()

/// <summary>Requires the supplied dictionary or set to use the default key comparer.</summary>
[<AttributeUsage(AttributeTargets.Parameter)>]
type DefaultComparerAttribute() = inherit Attribute()
