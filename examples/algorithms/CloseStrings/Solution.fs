namespace LeetCode.CloseStrings

/// Count lowercase letters and compare the frequency groups they form.
type Solution() =
    static member private Profile(text: string, counts: int[]) =
        let mutable i = 0
        while i < text.Length do
            let slot = int text[i] - int 'a'
            counts[slot] <- counts[slot] + 1
            i <- i + 1

    /// How many letters occur exactly f times?
    static member private Multiplicity(counts: int[], f: int) =
        let mutable total = 0
        let mutable i = 0
        while i < counts.Length do
            if counts[i] = f then total <- total + 1
            i <- i + 1
        total

    /// Reordering preserves counts. Exchanging two present letters swaps their counts.
    member _.CloseStrings(word1: string, word2: string) =
        if word1.Length <> word2.Length then false
        else
            let a = Array.zeroCreate<int> 26
            let b = Array.zeroCreate<int> 26
            Solution.Profile(word1, a)
            Solution.Profile(word2, b)
            let mutable same = true
            let mutable i = 0
            while same && i < a.Length do
                if (a[i] = 0) <> (b[i] = 0) then same <- false
                i <- i + 1
            let limit = word1.Length + 1
            let mutable f = 0
            while same && f < limit do
                if Solution.Multiplicity(a, f) <> Solution.Multiplicity(b, f) then same <- false
                f <- f + 1
            same
