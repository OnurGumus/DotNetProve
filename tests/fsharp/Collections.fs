module Collections

[<Prove>]
let mapRoundTrip (m: Map<int,int>) k v =
    let next = Map.add k v m
    Map.containsKey k next && Map.find k next = v && next.[k] = v

[<Prove>]
let persistent (m: Map<int,int>) k v =
    let next = m.Add(k,v)
    let removed = next.Remove(k)
    not (removed.ContainsKey k) && next.[k] = v &&
    next.Count = (if m.ContainsKey k then m.Count else m.Count + 1)

[<Prove>]
let tryFind (m: Map<int,int>) k =
    match Map.tryFind k m with
    | Some v -> m.ContainsKey k && m.[k] = v
    | None -> not (m.ContainsKey k)

[<Prove>]
let emptyMap (k:int) (v:int) =
    let m = Map.empty |> Map.add k v |> Map.remove k
    Map.isEmpty m && Map.count m = 0

// A persistent removal can allocate a new path through the tree.
[<NoAlloc; ProveFails("allocates: calls Microsoft.FSharp.Collections.FSharpMap`2::Remove")>]
let removeMayAllocate (m:Map<int,int>) k =
    Prove.Assume(m.ContainsKey k)
    m.Remove k

[<Prove>]
let setRoundTrip (s: Set<int>) k =
    let added = s.Add k
    let removed = Set.remove k added
    Set.contains k added && not (removed.Contains k) &&
    Set.count added = removed.Count + 1

[<Prove>]
let setEmpty (k:int) =
    let s = Set.empty |> Set.add k |> Set.add k
    s.Count = 1 && Set.isEmpty (s.Remove k)

[<Prove>]
let singleton (k:int) =
    let s = Set.singleton k
    not s.IsEmpty && s.Contains k

[<ProveFails("missing key")>]
let missing (k:int) = Map.find k (Map.empty<int,int>)

[<ProveFails("returns false")>]
let overwrite (k:int) =
    let m = Map.empty |> Map.add k 1 |> Map.add k 2
    m.[k] = 1

[<Prove>]
let setOfList (a:int) (b:int) =
    let keys = Set.ofList [a; b; a]
    keys.Count = (if a = b then 1 else 2)

[<Prove>]
let mapOfList (k:int) (v:int) =
    let m = Map.ofList [k, 0; k, v]
    m.Count = 1 && m.[k] = v

[<Prove>]
let setLiteral (a:int) =
    let values = set [a; a]
    values.Count = 1

[<Prove>]
let tryInstance (m:Map<int,int>) (k:int) =
    match m.TryFind(k) with
    | Some v -> m.[k] = v
    | None -> not(m.ContainsKey k)

[<Prove>]
let branchMap (m:Map<int,int>) k c =
    let next = if c then m.Add(k, 0) else m.Remove k
    next.ContainsKey k = c

[<Prove>]
let mutableSet ([<DefaultComparer>] s: System.Collections.Generic.HashSet<int> | null) k =
    match s with
    | null -> true
    | s ->
        s.Add k |> ignore
        s.Contains k

[<Prove>]
let originalMapUnchanged (m:Map<int,int>) k v =
    let had = m.ContainsKey k
    let next = m.Add(k,v)
    next.[k] = v && m.ContainsKey k = had

[<Prove>]
let stringMap (k:string) (v:string) =
    let m = Map.ofList [k, v]
    m.[k] = v

[<Prove>]
let atLeastTwo (s:Set<int>) x y =
    x = y || not (s.Contains x && s.Contains y) || s.Count >= 2

[<Prove>]
let missingBooleanKey (m: Map<bool, int>) =
    m.ContainsKey true || m.Count <= 1

// With no lookups, a string map must still allow multiple unseen keys.
[<ProveFails("returns false")>]
let stringMapCannotHoldTwo (m: Map<string, int>) =
    m.Count <> 2

// A 32-bit key space still has more than Int32.MaxValue possible keys
// after two are ruled out. This exercises the symbolic count boundary.
[<ProveFails("returns false")>]
let wideKeysLoseCapacity (s: Set<int>) =
    s.Contains 0 || s.Contains 1 || s.Count < System.Int32.MaxValue

open System

// The inputs range over all bit patterns, including NaNs and both zeros.
[<Prove>]
let mapHalf (k:int) (x:Half) =
    let m = Map.add k x Map.empty
    let y = m.[k]
    x.Equals(y) && Half.IsNegative x = Half.IsNegative y

[<Prove>]
let mapSingle (k:int) (x:float32) =
    let m = Map.add k x Map.empty
    let y = m.[k]
    x.Equals(y) && Single.IsNegative x = Single.IsNegative y

[<Prove>]
let mapDouble (k:int) (x:float) =
    let m = Map.add k x Map.empty
    let y = m.[k]
    x.Equals(y) && Double.IsNegative x = Double.IsNegative y

// Every input can contain keys other than the ones mentioned in the spec.
[<Prove>]
let unionMember (a: Set<int>) b k =
    Set.contains k (Set.union a b) = (Set.contains k a || Set.contains k b)

[<Prove>]
let intersectionMember (a: Set<int64>) b k =
    Set.contains k (Set.intersect a b) = (Set.contains k a && Set.contains k b)

[<Prove>]
let differenceMember (a: Set<uint64>) b k =
    Set.contains k (Set.difference a b) = (Set.contains k a && not (Set.contains k b))

[<Prove>]
let onlyEligible (eligible: Set<int>) (applied: Set<int>) (excluded: Set<int>) =
    let paid = Set.difference (Set.intersect eligible applied) excluded
    Set.isSubset paid eligible && Set.isSubset paid applied &&
        Set.isEmpty (Set.intersect paid excluded)

[<Prove>]
let subsetTransitive (a: Set<int>) b c =
    Prove.Assume(Set.isSubset a b)
    Prove.Assume(Set.isSubset b c)
    Set.isSuperset c a

[<Prove>]
let subsetMember (a: Set<int>) b k =
    Prove.Assume(Set.isSubset a b)
    not (Set.contains k a) || Set.contains k b

[<Prove>]
let strictExtension (a: Set<int>) k =
    let b = Set.add k a
    Set.isSubset a b && Set.isProperSuperset b a = not (a.Contains k) &&
        Set.isProperSubset a b = (a <> b)

[<Prove>]
let setRelations (a: Set<int>) (b: Set<int>) =
    a.IsSubsetOf(b) = b.IsSupersetOf(a) &&
    a.IsProperSubsetOf(b) = b.IsProperSupersetOf(a) &&
    a.IsProperSubsetOf(b) = (a.IsSubsetOf(b) && a <> b)

[<Prove>]
let recombine (a: Set<int>) (b: Set<int>) =
    let remaining = a - b
    remaining + Set.intersect a b = a && Set.isEmpty (remaining - a)

[<Prove>]
let distributeSets (a: Set<int>) b c =
    Set.intersect a (Set.union b c) = Set.union (Set.intersect a b) (Set.intersect a c)

[<Prove>]
let setOverlap (a: Set<byte>) b =
    let both = Set.intersect a b
    let all = Set.union a b
    all.Count + both.Count = a.Count + b.Count && all.Count <= 256

[<Prove>]
let setBooleanDomain (s: Set<bool>) =
    (Set.union s (set [true; false])).Count = 2

[<Prove>]
let setStrings (x: string) y =
    let a = Set.ofList [x; y; x]
    let rest = Set.difference a (Set.singleton y)
    rest.Count = (if x = y then 0 else 1) && not (Set.contains y rest)

[<Prove>]
let updateUnion (a: Set<byte>) b k =
    let all = Set.union a b
    let next = all.Remove(k).Add(k)
    next.Count = (if all.Contains k then all.Count else all.Count + 1) &&
        Set.isSubset all next && next.Contains k

[<Prove>]
let chooseSet (a: Set<int>) b branch =
    let chosen = if branch then Set.intersect a b else a
    Set.isSubset chosen a && (not branch || Set.isSubset chosen b)

[<ProveFails("returns false")>]
let wrongBeneficiaries () =
    let eligible = set [1; 2]
    let applied = set [2; 3]
    let paid = Set.union eligible applied
    Set.isSubset paid eligible

[<ProveFails("returns false")>]
let wrongDifference () =
    let ids = Set.singleton 1
    Set.difference ids Set.empty = Set.difference Set.empty ids

[<ProveFails("returns false")>]
let wrongProperSubset () =
    let ids = Set.ofList [1; 1]
    Set.isProperSubset ids (Set.add 1 ids)

// No key is mentioned. The two singletons can still have different members.
[<ProveFails("returns false")>]
let equalCountsAreInsufficient (a: Set<int>) (b: Set<int>) =
    Prove.Assume(a.Count = 1 && b.Count = 1)
    Set.isSubset a b

[<Prove>]
let namedAndOtherKeys (a: Set<int>) k =
    Prove.Assume(a.Count = 2 && a.Contains k)
    let rest = Set.difference a (Set.singleton k)
    rest.Count = 1 && Set.isProperSubset rest a && not (rest.Contains k)

[<Prove>]
let stringSetUpdate (a: Set<string>) k =
    let one = Set.singleton k
    let extended = Set.union a one
    Set.isSubset one extended && Set.difference extended one = Set.remove k a

[<Prove>]
let tenSetUnion (a: Set<int>) b c d e f g h i j =
    Set.isSubset (a + j) (a + b + c + d + e + f + g + h + i + j)

[<ProveFails("skipped: set algebra with more than ten input sets of one key type")>]
let tooManySets (a: Set<int>) b c d e f g h i j k =
    Set.isSubset a (a + b + c + d + e + f + g + h + i + j + k)
