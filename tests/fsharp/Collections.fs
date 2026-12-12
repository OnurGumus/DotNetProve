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
