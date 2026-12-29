module LeetCode.CombinationSum.Proof

/// The guard rejects only when too few distinct digits remain or the next digit exceeds the budget.
[<Prove; NoThrow; NoOverflow>]
let SafePruning (first: int) (left: int) (sum: int) =
    Prove.Assume(1 <= first && first <= 10)
    Prove.Assume(1 <= left && left <= 9)
    Prove.Assume(0 <= sum && sum <= 60)
    Solution.CanStart(first, left, sum) = (9 - first + 1 >= left && sum - first >= 0)

/// Any feasible next choice is reached before the guard can stop the ascending scan.
[<Prove; NoThrow; NoOverflow>]
let FeasibleChoice (first: int) (digit: int) (choice: int) (left: int) (sum: int) =
    Prove.Assume(1 <= first && first <= digit && digit <= choice && choice <= 9)
    Prove.Assume(1 <= left && left <= 9 && left - 1 <= 9 - choice)
    Prove.Assume(choice <= sum && sum <= 60)
    Solution.CanStart(digit, left, sum) && sum - choice >= 0 && 10 - (choice + 1) >= left - 1

/// Backtracking can overwrite any slot without changing any position in an emitted row.
[<Prove; NoThrow; NoOverflow>]
let IndependentRow (digits: int[]) (slot: int) (index: int) (replacement: int) =
    Prove.Assume(2 <= digits.Length && digits.Length <= 9)
    Prove.Assume(0 <= slot && slot < digits.Length && 0 <= index && index < digits.Length)
    let before = digits[index]
    let copy = Solution.Snapshot(digits)
    digits[slot] <- replacement
    copy.Length = digits.Length && copy[index] = before

/// Mark each returned subset once. Independently classify all nine-bit masks.
[<Prove; NoThrow; NoOverflow>]
let EverySubset () =
    let k = Prove.EachInt(2, 9)
    let n = Prove.EachInt(1, 60)
    let rows = Solution().CombinationSum3(k, n)
    let seen = Array.zeroCreate<bool> 512
    let mutable valid = true
    for i = 0 to rows.Count - 1 do
        let row = rows[i]
        valid <- valid && row.Count = k
        let mutable mask = 0
        let mutable previous = 0
        for j = 0 to row.Count - 1 do
            let digit = row[j]
            valid <- valid && previous < digit && digit <= 9
            mask <- mask ||| (1 <<< (digit - 1))
            previous <- digit
        valid <- valid && not seen[mask]
        seen[mask] <- true
    for mask = 0 to 511 do
        let mutable count = 0
        let mutable total = 0
        for d = 1 to 9 do
            if mask &&& (1 <<< (d - 1)) <> 0 then
                count <- count + 1
                total <- total + d
        valid <- valid && seen[mask] = (count = k && total = n)
    valid
