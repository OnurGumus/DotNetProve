// A small bank: accounts with a cap, a daily withdrawal limit and a freeze,
// transfers with a fee, and commands. Every member and function with a
// contract is proved; the [<Prove>] functions are properties of using them.
//
//   dotnet build -c Release && dotnet prove bin/Release/net10.0/Bank.dll
module Bank

open System.Diagnostics.Contracts

[<Literal>]
let MaxBalance = 1_000_000_000_00L   // cents
[<Literal>]
let MaxAmount = 1_000_000_00L

// An account: never below zero, never past the cap; withdrawals in a day
// stay within its daily limit; a frozen one doesn't move.
type Account =
    val mutable private balance: int64
    val mutable private withdrawnToday: int64
    val private dailyLimit: int64
    val mutable private frozen: bool

    new(dailyLimit: int64) =
        Contract.Requires(dailyLimit > 0L && dailyLimit <= MaxAmount)
        { balance = 0L; withdrawnToday = 0L; dailyLimit = dailyLimit; frozen = false }

    [<ContractInvariantMethod>]
    member private this.ObjectInvariant() =
        Contract.Invariant(this.balance >= 0L && this.balance <= MaxBalance)
        Contract.Invariant(this.withdrawnToday >= 0L && this.withdrawnToday <= this.dailyLimit)
        Contract.Invariant(this.dailyLimit > 0L && this.dailyLimit <= MaxAmount)

    member this.Balance = this.balance
    member this.Frozen = this.frozen
    member this.CanWithdraw(amount: int64) =
        not this.frozen && amount > 0L && amount <= this.balance
        && amount <= this.dailyLimit - this.withdrawnToday
    member this.CanDeposit(amount: int64) =
        not this.frozen && amount > 0L && amount <= MaxAmount && amount <= MaxBalance - this.balance

    member this.Deposit(amount: int64) =
        Contract.Requires(this.CanDeposit amount)
        Contract.Ensures((this.balance = Contract.OldValue(this.balance) + amount))
        Contract.Ensures((this.frozen = Contract.OldValue(this.frozen)))
        this.balance <- this.balance + amount

    member this.Withdraw(amount: int64) =
        Contract.Requires(this.CanWithdraw amount)
        Contract.Ensures((this.balance = Contract.OldValue(this.balance) - amount))
        Contract.Ensures((this.frozen = Contract.OldValue(this.frozen)))
        this.balance <- this.balance - amount
        this.withdrawnToday <- this.withdrawnToday + amount

    member this.Freeze() =
        Contract.Ensures(this.frozen)
        Contract.Ensures((this.balance = Contract.OldValue(this.balance)))
        this.frozen <- true

    // A new day: the daily limit starts over.
    member this.NewDay() =
        Contract.Ensures((this.balance = Contract.OldValue(this.balance)))
        Contract.Ensures((this.frozen = Contract.OldValue(this.frozen)))
        this.withdrawnToday <- 0L

type Outcome =
    | Done
    | Refused

// Moves amount from one account to another, and a fee to the bank's own
// account. All three distinct; all or nothing.
let transfer (from: Account) (to': Account) (bank: Account) (amount: int64) (fee: int64) =
    Contract.Requires(not (obj.ReferenceEquals(from, to')) && not (obj.ReferenceEquals(from, bank)) && not (obj.ReferenceEquals(to', bank)))
    Contract.Requires(fee >= 0L && fee <= 100_00L)
    // Done: amount and fee leave from, amount reaches to', the fee the
    // bank. Refused: nothing moves. (So no money is made or lost.)
    Contract.Ensures(not (Contract.Result<Outcome>().IsDone) || from.Balance = Contract.OldValue(from.Balance) - amount - fee)
    Contract.Ensures(not (Contract.Result<Outcome>().IsDone) || to'.Balance = Contract.OldValue(to'.Balance) + amount)
    Contract.Ensures(not (Contract.Result<Outcome>().IsDone) || bank.Balance = Contract.OldValue(bank.Balance) + fee)
    Contract.Ensures(Contract.Result<Outcome>().IsDone || from.Balance = Contract.OldValue(from.Balance))
    Contract.Ensures(Contract.Result<Outcome>().IsDone || to'.Balance = Contract.OldValue(to'.Balance))
    Contract.Ensures(Contract.Result<Outcome>().IsDone || bank.Balance = Contract.OldValue(bank.Balance))
    Contract.Ensures((from.Balance + to'.Balance + bank.Balance = Contract.OldValue(from.Balance) + Contract.OldValue(to'.Balance) + Contract.OldValue(bank.Balance)))
    // A frozen account never pays.
    Contract.Ensures(not (Contract.OldValue(from.Frozen)) || from.Balance = Contract.OldValue(from.Balance))
    if amount <= 0L || amount > MaxAmount then Refused
    elif fee > 0L && not (bank.CanDeposit fee) then Refused
    elif not (from.CanWithdraw(amount + fee)) || not (to'.CanDeposit amount) then Refused
    else
        from.Withdraw(amount + fee)
        to'.Deposit amount
        if fee > 0L then bank.Deposit fee
        Done

type Command =
    | Pay of amount: int64
    | Collect of amount: int64
    | Freeze

// One command on one account; refused ones change nothing.
let apply (acc: Account) (cmd: Command) =
    Contract.Ensures(not (Contract.OldValue(acc.Frozen)) || acc.Balance = Contract.OldValue(acc.Balance))
    Contract.Ensures(acc.Balance >= 0L)
    Contract.Ensures(Contract.Result<bool>() || acc.Balance = Contract.OldValue(acc.Balance) && acc.Frozen = Contract.OldValue(acc.Frozen))
    match cmd with
    | Pay amount when acc.CanDeposit amount -> acc.Deposit amount; true
    | Collect amount when acc.CanWithdraw amount -> acc.Withdraw amount; true
    | Freeze -> acc.Freeze(); true
    | _ -> false

// A transfer touches only the three accounts it is given: a fourth keeps
// its balance (the call can reach nothing else).
[<Prove>]
let otherAccountsUntouched (a: Account) (b: Account) (c: Account) (bank: Account) (x: int64) =
    Prove.Assume(not (obj.ReferenceEquals(a, b)) && not (obj.ReferenceEquals(a, c)) && not (obj.ReferenceEquals(b, c)))
    Prove.Assume(not (obj.ReferenceEquals(a, bank)) && not (obj.ReferenceEquals(b, bank)) && not (obj.ReferenceEquals(c, bank)))
    let c0 = c.Balance
    transfer a b bank x 50L |> ignore
    c.Balance = c0

// A frozen account pays nothing, whatever amount and fee are asked.
[<Prove>]
let frozenStays (a: Account) (b: Account) (bank: Account) (x: int64) (fee: int64) =
    Prove.Assume(not (obj.ReferenceEquals(a, b)) && not (obj.ReferenceEquals(a, bank)) && not (obj.ReferenceEquals(b, bank)))
    Prove.Assume(fee >= 0L && fee <= 100_00L)
    a.Freeze()
    let before = a.Balance
    transfer a b bank x fee |> ignore
    a.Balance = before

// Wrong, and reported so: "a can afford x" doesn't mean the transfer goes
// through, as the fee counts against a's balance and daily limit too.
[<ProveFails("returns false")>]
let enoughMeansDone (a: Account) (b: Account) (bank: Account) (x: int64) =
    Prove.Assume(not (obj.ReferenceEquals(a, b)) && not (obj.ReferenceEquals(a, bank)) && not (obj.ReferenceEquals(b, bank)))
    Prove.Assume(a.CanWithdraw x && b.CanDeposit x && bank.CanDeposit 100L)
    (transfer a b bank x 100L).IsDone

// Two calls share the middle account and the fee account. Each call
// can be refused independently.
[<Prove>]
let twoTransfers (a: Account) (b: Account) (c: Account) (bank: Account) (x: int64) (y: int64) =
    Prove.Assume(not (obj.ReferenceEquals(a, b)) && not (obj.ReferenceEquals(a, c)) && not (obj.ReferenceEquals(b, c)))
    Prove.Assume(not (obj.ReferenceEquals(a, bank)) && not (obj.ReferenceEquals(b, bank)) && not (obj.ReferenceEquals(c, bank)))
    let total = a.Balance + b.Balance + c.Balance + bank.Balance
    transfer a b bank x 50L |> ignore
    transfer b c bank y 50L |> ignore
    a.Balance + b.Balance + c.Balance + bank.Balance = total
