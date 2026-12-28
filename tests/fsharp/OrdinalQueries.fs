module OrdinalQueries

open System
open System.Linq

[<Prove; NoThrow; NoOverflow>]
let orderedPage (keys: string[]) (size: int) =
    Prove.Assume(not (keys.Contains(Unchecked.defaultof<string>)))
    let ordered = keys.Order(StringComparer.Ordinal).ToArray()
    let page = Array.sub ordered 0 (min (max 0 size) keys.Length)
    page.SequenceEqual(keys.Order(StringComparer.Ordinal).Take(size).ToArray())

[<Prove; NoThrow; NoOverflow>]
let prefixLimit (keys: string[]) (prefix: string) (limit: int) =
    Prove.Assume(not (keys.Contains(Unchecked.defaultof<string>)))
    Prove.Assume(0 <= limit)
    let page =
        keys.Order(StringComparer.Ordinal)
            .Where(fun k -> k.StartsWith(prefix, StringComparison.Ordinal)).Take(limit).ToArray()
    page.Length <= keys.Length && page.Length <= limit
