module Rounds

open System
open System.Runtime.CompilerServices

[<NoEscape>]
let size n =
    temporary {
        let cells: int[] = Array.zeroCreate n
        return cells.Length
    }

[<NoEscape>]
let copy (s: string) =
    temporary { return s + "!" }

[<NoEscape>]
let fill n =
    temporary {
        let cells: int[] = Array.zeroCreate n
        cells.[0] <- 1
    }

let mutable saved: int[] = [||]

[<NoEscape>]
let stash n =
    temporary {
        let cells: int[] = Array.zeroCreate n
        saved <- cells
        return cells.Length
    }

[<NoEscape>]
let readList () =
    temporary {
        let order = ResizeArray<string>()
        order.Add("Soup")
        order.Add("Bread")
        return order.Count
    }

let echo (s: string) = String(s.AsSpan())

[<NoEscape>]
let frameRound () =
    temporary {
        let cells: int[] = Array.zeroCreate 16
        let text = echo "ab" + echo "cd"
        return cells.Length + text.Length
    }

let mutable savedText = ""

[<NoEscape>]
let stashText (s: string) =
    temporary {
        let text = echo s
        savedText <- text
        return text
    }

[<NoEscape>]
let choose (first: bool) =
    temporary {
        if first then return echo "ab" + "cd"
        else return "x"
    }

[<NoEscape>]
let stashOnBranch (first: bool) =
    temporary {
        if first then return "x"
        else
            let text = echo "ab"
            savedText <- text
            return text
    }

[<NoEscape>]
let readCell () =
    temporary {
        let cells = Array.zeroCreate<int> 1
        cells.[0] <- 20
        return cells.[0]
    }

[<MethodImpl(MethodImplOptions.NoInlining)>]
let private consume ([<Owned>] data: int[]) = data.Length

[<NoEscape; CheckOwnership>]
let handoff n =
    temporary {
        let data = Array.zeroCreate<int> n
        return consume data
    }

[<NoEscape; CheckOwnership>]
let afterMove n =
    temporary {
        let data = Array.zeroCreate<int> n
        let length = consume data
        return data.Length + length
    }
