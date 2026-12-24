# Objects, types and references

You change a field through one variable, and a value you read through another variable
changes too. Many bugs with objects come down to this. This page says what the prover
knows about objects: which fields a call can change, whether a method returned a new
object or an existing one, and which types it can follow.

| Your question | Section |
| --- | --- |
| Why does the counterexample use the same object twice? | [Two references to one object](#two-references-to-one-object) |
| Does a saved value stay the same across a call? | [Preserving immutable data across calls](#preserving-immutable-data-across-calls) |
| Which fields can this call change? | [Inferring field writes across calls](#inferring-field-writes-across-calls) |
| Did I get a copy or the original? | [Fresh and borrowed results](#fresh-and-borrowed-results) |
| What does `reaches more ... objects` mean? | [Following object references](#following-object-references) |
| Which classes, interfaces and unions can it check? | [Runtime types](#runtime-types) |
| Can it follow pointers to locals? | [Stack addresses](#stack-addresses) |

## Two references to one object

This F# test creates one ledger and gives it two names:

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Frames.fs"
[<ProveFails("returns false")>]
let fixedBindingMutableObject () =
    let selected = { Posted = 1 }
    let alias = selected
    alias.Posted <- 7
    selected.Posted = 1
```

`let alias = selected` copies the reference. Both names lead to the same ledger, so
after `alias.Posted <- 7`, `selected.Posted` is 7 as well. The last line claims it is
still 1, which is false. `ProveFails` says that this failure is expected. A C# class
behaves the same way after `var alias = selected;`.

An **alias** is a second reference to an object you can already reach.

Two parameters of the same type can be aliases as well. The caller may pass one object for both, and the
prover considers that case unless you rule it out:

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Bindings.fs"
[<ProveFails("returns false")>]
let overlappingInputs (left: Ledger) (right: Ledger) =
    let before = left.Posted
    right.Posted <- before + 1
    left.Posted = before
```

The counterexample tells you when two inputs are one object:

```text
returns false at Bindings::overlappingInputs when left = { Posted = 0 } (when right is left)
```

`left.Posted` starts at 0. Writing 1 through `right` changes it to 1. If your rule is
only about different objects, say so in the claim with
`obj.ReferenceEquals(left, right) || ...`, or in C# with `ReferenceEquals(left, right) || ...`.

## What the prover can model

- scalars (single values such as numbers and Booleans), enums, spans and arrays
- structs and classes
- C# and F# records and unions
- nulls
- closed class hierarchies, where every derived class is known, including C# 15
  `closed class`

It supports contracts, object invariants (rules that every object of a type must
keep), bounded loops and [loops proved by induction](../topics/loops.md).

**Check the assembly that defines the type.** The prover checks constructors
and factories, the methods that create objects, in the specs assembly. It trusts
invariants and private F# union cases in referenced assemblies. Prove those assemblies
separately.

## Preserving immutable data across calls

**Can another reference change the value you saved?** Suppose a helper
edits a draft quote. If the draft and original share a line, both see the
edit. [Run the ownership example in C# or F#](../how-to/check-ownership.md).

A read-only variable, field or view doesn't always mean that the data stays the same:

| What you have | What stays fixed | What can still change |
| --- | --- | --- |
| F# `let selected = ledger` | Which ledger `selected` names | A mutable field such as `selected.Posted` |
| C# `readonly` reference field | The reference after initialization | The object it points to |
| `IReadOnlyList<T>` over an array | The interface offers reads only | The owner can replace an element |
| `ReadOnlySpan<char>` over a `char[]` | The span gives read access to a range | A write to the array can change a character |
| `string` | Every UTF-16 code unit | A variable can be reassigned if its binding allows it |

The span row looks like this in the [C# tests](../../tests/immutability/Frames.cs). The
claim fails, because `view[0]` is `'b'` after the write to the array:

```csharp
[ProveFails("returns false")]
static bool SpanObservesOwner()
{
    var chars = new[] { 'a' };
    ReadOnlySpan<char> view = chars;
    chars[0] = 'b';
    return view[0] == 'a';
}
```

For a string, `text.AsSpan()[i]` and `text[i]` agree for every valid index.

### When a caller can keep a fact

A helper can update a ledger while the original request keeps its
amount. To prove that, the prover needs to account for the helper's writes and verify
that the request is **deeply immutable**: neither the request nor anything it points to
can change. It checks three things.

1. **Type.** A reference record or class must be sealed, non-generic
   and derived directly from `object`. The prover checks all cases of
   supported F# reference unions.
2. **Fields.** Every instance field must be read-only after initialization.
   Compiler-generated C# `init` accessors qualify. Calling an initializer
   still counts as a write.
3. **Contents.** Primitive values, strings and enums qualify. For F#
   options, value options, results, lists and maps, the payloads and keys
   must qualify too. A deeply immutable F# record keeps its fields even when
   the prover cannot determine which other objects a contracted call writes.
   An array, writable field or unknown implementation blocks inference.

A type can refer to itself, as a linked node does. The prover visits such recursive
types once per traversal and checks every branch before accepting a cycle. The
[object limit](#following-object-references) applies to the references a method follows.

Examples in the test suite include a [C# invoice](../../tests/immutability/Frames.cs),
an [F# request](../../tests/fsharp/Records.fs) and an [F# customer history](../../tests/immutability-fsharp/Frames.fs).

### When two branches pick the same object

`let selected = if flag then left else right` can select the same ledger
on both paths, because `left` and `right` may be aliases. If both choices are non-null,
the result is non-null. Guard a nullable choice before reading a field.

- **Reassignment.** F# requires `let mutable` to reassign a local. An
  ordinary C# local allows reassignment. The prover follows stores in
  the compiled IL, the instructions in your DLL. In Release,
  [`fixedBinding` and `neverRebound`](../../tests/immutability-fsharp/Frames.fs), one with
  `let` and one with `let mutable`, compile to identical IL.
- **Mutation.** In [`branchAliases`](../../tests/immutability-fsharp/Bindings.fs),
  writes through `alias` and `selected` accumulate on the same ledger.
  See also [bindings inside loops](../topics/loops.md).

## Inferring field writes across calls

After a call, which fields still have their old values? The prover works this out by
following each write in the helper back to the object the caller passed. It tracks direct
calls, setters, locals and possible targets on each branch. You don't need a contract
that lists the unchanged fields.

| Example | What can change? | What the caller keeps |
| --- | --- | --- |
| [Credit a ledger](../../tests/immutability-fsharp/Effects.fs) | The ledger balance | The ledger tag and the customer's fields |
| [Post to the same account](../../tests/immutability/Effects.cs) | Both the source revision and destination balance | The account tag |
| [Write through a holder](../../tests/immutability-fsharp/Effects.fs) | `branch.Holder.Account.Balance` | The account reference and its tag |

### Check the object that receives the write

Two distinct holders can share an account. Compare their **accounts**
when checking that a credit leaves the other balance alone. In this test, comparing the
holders isn't enough. `creditHolder` adds 1 to the holder's account if the holder is active:

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Effects.fs"
[<ProveFails("returns false")>]
let nestedAlias (first: Holder) (second: Holder) =
    Prove.Assume(not (obj.ReferenceEquals(first, second)))
    let before = second.Account.Balance
    creditHolder first |> ignore
    second.Account.Balance = before
```

The counterexample has two holders with one account, shown as `Account#1` in both:

```text
when first = { Active = true, Account = Account#1 }, second = { Active = false, Account = Account#1 }, Account#1 = { Balance = 255, Tag = 0 }
```

- [`nestedAlias`](../../tests/immutability-fsharp/Effects.fs) is the test above.
- [`NestedDirectAlias`](../../tests/immutability/Effects.cs) passes that account as a separate argument too.

The prover follows reference fields and simple getters on sealed classes and F# records.

### Check when the write runs

A helper may write only under a condition. Here `add` changes the ledger's balance:

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Effects.fs"
let applyCredit (customer: Customer) (ledger: Account) =
    Contract.Ensures(Contract.Result<bool>())
    if customer.Active then add customer.Credit ledger
    true

[<Prove>]
let inactivePreservesBalance (customer: Customer) (ledger: Account) =
    let before = ledger.Balance
    let active = customer.Active
    applyCredit customer ledger |> ignore
    active || ledger.Balance = before
```

Only an active customer can change the balance. An inactive customer
keeps the old value, so [`inactivePreservesBalance`](../../tests/immutability-fsharp/Effects.fs)
proves. Use a postcondition to specify the new balance on the active path. If the helper
chooses between two distinct accounts, the other account keeps its balance.

**Which conditions it understands.** Direct Boolean tests, and 32-bit integer
comparisons against arguments, constants and scalar fields, including simple getters. It
follows these conditions through direct helper calls, meaning calls that can't be
overridden or go through an interface or delegate. An unrecognized condition leaves
the write possible.

**When it keeps a condition.** Only when every path to the write requires it. An earlier
store may already have changed the tested field through an alias. A later test of that
field then cannot rely on its value on entry. In
[`NestedGuardAlias`](../../tests/immutability/Effects.cs), changing `control.Tag`
enables a write guarded by `holder.Account.Tag` when `control` is that account.

**In loops.** The same analysis can preserve fields across
[annotated loop iterations](../topics/loops.md) when the guard, the condition around the
write, stays stable.

**When it gives up.** These can force the prover to forget whole objects or all writable
memory:

- replacing a reference along the path
- an unknown receiver, meaning that it can't tell which object is written
- open dispatch, a virtual or interface call whose target isn't known
- an indirect write, through an address such as a `ref`
- a loop inside a helper
- a recursive call

Existing `Pure` and [`Prove.Modifies`](../topics/arrays.md#array-frame-conditions) checks
still apply.

## Fresh and borrowed results

A helper can return a **fresh** object, one it created, or a **borrowed** reference to an
object that already existed. The difference matters when the caller writes through the
result.

[Check ownership of a copy in C# and F#](../how-to/check-ownership.md)
walks through a draft that shares a mutable line with the original quote.
To prevent reuse after a handoff, try the experimental
[`[Owned]` and `[BorrowedFrom]` checks](../topics/ownership-transfers.md).

In this example the two local bindings, `copy` and `alias`, have the same type. A stable
F# `let` binding can hold a new record or a reference to someone else's record.

```fsharp
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

type Account = { mutable Balance: int; Tag: int }
type Holder = { Account: Account }

[<MethodImpl(MethodImplOptions.NoInlining)>]
let freshAccount (source: Account) =
    Contract.Ensures(Contract.Result<Account>().Balance = source.Balance)
    { source with Tag = 1 }

[<MethodImpl(MethodImplOptions.NoInlining)>]
let borrowAccount (holder: Holder) =
    Contract.Requires(true)
    holder.Account

[<Prove>]
let update (holder: Holder) =
    let before = holder.Account.Balance
    let copy = freshAccount holder.Account
    let alias = borrowAccount holder
    copy.Balance <- 0
    let preserved = holder.Account.Balance = before
    alias.Balance <- 7
    preserved && holder.Account.Balance = 7 && copy.Balance = 0
```

`NoInlining` keeps both contracts in their own methods in a Release build.

Suppose the balance starts at 5. Writing `copy.Balance` leaves it at 5, because
`freshAccount` made a new record. Writing `alias.Balance` changes
`holder.Account.Balance` to 7, because `borrowAccount` returned the holder's own account.

The prover infers these identities, meaning which references name the same object, from
the helpers' compiled bodies, even when their contracts say nothing about identity. Use a
postcondition to specify which values a new record contains. In
[the F# tests](../../tests/immutability-fsharp/Ownership.fs), `ownedCopy` also checks that
two calls produce independent records.

The same helper can return a new object on one branch and an argument
on another. In [the C# example](../../tests/immutability/Ownership.cs),
`CopyOrBorrow(account, copy)` returns the original exactly when `copy` is
false:

```csharp
static Account CopyOrBorrow(Account account, bool copy)
{
    Contract.Requires(true);
    if (copy) return Fresh(account.Balance);
    return account;
}
```

If the prover cannot interpret a test, it keeps all possible
origins. Two different arguments or fields can still share one object.

The following sections cover more patterns. Look up the one that matches your helper.

### Copies that share a child

A fresh outer record can still share a mutable child, an object it points to. In
[`deactivate`](../../tests/immutability-fsharp/Ownership.fs),
`{ source with Active = false }` creates a distinct holder and copies the
reference to `source.Account`:

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Ownership.fs"
[<MethodImpl(MethodImplOptions.NoInlining)>]
let deactivate (source: Holder) =
    Contract.Ensures(not (Contract.Result<Holder>().Active))
    { source with Active = false }

[<ProveFails("returns false")>]
let shallowSharesChild () =
    let source = { Active = true; Account = { Balance = 1; Tag = 0 } }
    let copy = deactivate source
    copy.Account.Balance <- 7
    source.Account.Balance = 1
```

Writing `copy.Account.Balance <- 7` changes the original account. The
`shallowSharesChild` counterexample starts with a balance of 1 and shows why expecting it
to stay 1 is wrong.

Related tests:

- In the same file, `copyHolder` chooses between the original account and a
  fresh account. The caller proves that the balance stays unchanged on the
  deep-copy path, where the account is copied too.
- `twoLevels` follows the account through another record.
- In [the C# tests](../../tests/immutability/Ownership.cs), `MakePair` can put the
  **same new account** in two fields. Updating the left account then changes the right
  one, while a separate call to `MakePair` produces independent accounts.

### Replacing a child before returning

A factory can build an object and then change one of its references:

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Ownership.fs"
[<MethodImpl(MethodImplOptions.NoInlining)>]
let makeWallet (source: Account) separate =
    Contract.Requires(true)
    let wallet = { Current = source; Original = source }
    let alias = wallet
    if separate then alias.Current <- freshAccount source
    wallet
```

In [`makeWallet`](../../tests/immutability-fsharp/Ownership.fs), both
`Current` and `Original` initially refer to the caller's account.
A second `let` binding names the same new wallet.

| `separate` | What the factory does | Effect of writing `wallet.Current.Tag` |
| --- | --- | --- |
| `true` | Replaces `Current` through the alias | The original account is left alone. |
| `false` | Nothing | The same write changes both views of the account. |

The prover follows this choice through another call in `ownedWalletFrame`.

A reference saved before a replacement still names the old child. In
[`RelinkAndWrite`](../../tests/immutability/Ownership.cs), the saved
reference receives a tag update and the new child receives a balance
update. Those writes can still reach the same account if the caller
passes it twice.

#### What this inference covers

- Direct contracted calls returning sealed classes or records without an object
  invariant. A contracted call is a call to a method that has a contract.
- A borrowed result can come from an argument or a stable field path, such as
  `holder.Account`.
- A fresh object can contain scalar fields and references to other sealed objects. Its
  simple local constructor must initialize every reference field directly from a
  parameter.
- The factory can replace a reference by a direct field assignment or a simple
  setter when the receiver resolves to one fresh allocation.

### Storing a reference in a caller's object

A fresh account can become shared before the factory returns:

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Ownership.fs"
[<MethodImpl(MethodImplOptions.NoInlining)>]
let install (wallet: Wallet) (account: Account) =
    Contract.Requires(true)
    wallet.Current <- account

[<MethodImpl(MethodImplOptions.NoInlining)>]
let publishCopy (wallet: Wallet) =
    Contract.Requires(true)
    let copy = freshAccount wallet.Original
    install wallet copy
    copy
```

[`publishCopy`](../../tests/immutability-fsharp/Ownership.fs) creates an account, calls
`install wallet copy` to store it in `wallet.Current`, then returns `copy`. Both paths
lead to the same account. Writing `copy.Tag <- 7` changes `wallet.Current.Tag` to 7. The
old account keeps its tag, even if both wallet fields originally pointed to it.

The destination matters:

- In `buildLocal`, the same `install` call updates a wallet that the factory just
  created. The caller first sees that wallet through the return value.
- In `refresh`, the helper returns nothing and the caller gets the new account through
  the field alone. Each call to `refresh` puts a different account in the wallet.

### When a helper can skip the assignment

In [`offerCopy`](../../tests/immutability-fsharp/Ownership.fs), the helper
always returns a new account. It calls `installIf wallet copy enabled`,
which stores the copy in the wallet only when `enabled` is true.
The caller in `conditionalEscape` saves the old account, calls the helper
and writes through the result.

| `enabled` | What `wallet.Current` names after the call | Effect of writing `copy.Tag` |
| --- | --- | --- |
| `true` | The returned copy | The new tag is visible through the wallet. |
| `false` | The original account | The wallet still shows the original tag. |

The prover follows the decision through direct calls. These
[C# tests](../../tests/immutability/Ownership.cs) show different ways to write it:

- [`ConditionalGuard`](../../tests/immutability/Ownership.cs): an early return
  keeps the old account when its tag is zero or negative.
- `ConditionalComparison`: the helper saves a comparison in a Boolean local
  and passes that decision to another helper.
- `ConditionalUnknown`: the prover cannot interpret the bit test, `(flags & 1) != 0`,
  that selects between the accounts. When it cannot resolve a condition, it keeps both
  possible references. It still proves that the field names either the old account or the
  proposed replacement.

### Reading between reference assignments

A helper can store a reference, read it back and then store another:

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Ownership.fs"
[<MethodImpl(MethodImplOptions.NoInlining)>]
let replaceTwice (wallet: Wallet) (next: Account) replace =
    Contract.Requires(true)
    install wallet (freshAccount wallet.Original)
    let saved = wallet.Current
    installIf wallet next replace
    saved
```

[`replaceTwice`](../../tests/immutability-fsharp/Ownership.fs) installs a fresh account,
saves `wallet.Current` in a local and then conditionally installs a different account. The
local still names the first account. In `linksBetweenWrites`, writing through that local
changes the wallet's current tag only when the second assignment was
skipped.

The same rule lets [`swap`](../../tests/immutability-fsharp/Ownership.fs)
exchange two fields. It saves the first account, assigns the second
account to the first field, then puts the saved account in the second
field. Both original references survive the swap.

Two arguments can name the same object, and then an assignment through one changes what
you read through the other. This helper is from the
[C# tests](../../tests/immutability/Ownership.cs):

```csharp
static Account Transfer(Pair first, Pair second, Account next)
{
    Contract.Requires(true);
    first.Left = next;
    var seen = second.Left;
    second.Left = first.Right;
    return seen;
}
```

[`Transfer`](../../tests/immutability/Ownership.cs) assigns
`next` to `first.Left`, reads `second.Left`, then assigns `first.Right`
to `second.Left`. It returns the reference it read between the writes.

| Arguments | Returned reference | Final `first.Left` | Final `second.Left` |
| --- | --- | --- | --- |
| Same object | `next` | `first.Right` | `first.Right` |
| Distinct objects | Original `second.Left` | `next` | `first.Right` |

#### Limits of reference tracking

- The prover follows reference assignments on known argument objects and
  local allocations through direct helpers, branches and simple property accessors.
- Each assignment needs a single identifiable receiver in the helper.
- Unknown reference origins or analysis limits can force the
  prover back to the ordinary contract model, where it knows only what the helper's
  contract says.
- This inference does not enforce exclusive access or restrict the lifetime of an alias.
  For that, see [ownership transfers](../topics/ownership-transfers.md).

### Combining reference and scalar writes

A helper can replace a child and update fields on both the old and
new children:

```fsharp no-check reason="Excerpt from tests/immutability-fsharp/Ownership.fs"
[<MethodImpl(MethodImplOptions.NoInlining)>]
let postReplacement (wallet: Wallet) (next: Account) replace =
    Contract.Ensures(wallet.Current.Balance = 7)
    let old = wallet.Current
    old.Tag <- 9
    installIf wallet next replace
    wallet.Current.Balance <- 7
    old
```

[`postReplacement`](../../tests/immutability-fsharp/Ownership.fs) saves `wallet.Current`,
writes the saved account's tag, optionally installs `next` and then writes
`wallet.Current.Balance`.

| Accounts on entry | Replace? | Whose tag can change? | Whose balance can change? |
| --- | --- | --- | --- |
| Distinct | Yes | Original | `next` |
| Distinct | No | Original | Original |
| Same account | Either | Shared account | Shared account |

The caller can prove that the other fields keep their values. To prove
the new balance is 7, it uses the helper's postcondition
`Contract.Ensures(wallet.Current.Balance = 7)`. The write analysis
identifies which fields may change. It supplies no value for a changed
scalar field.

In [`MoveAndPost`](../../tests/immutability/Ownership.cs), the helper
also increments the parent's revision. Its caller can still prove
that the parent's other reference stays the same. If that reference
points to `next`, it sees the new balance too.

**Helpers that throw.** A helper can throw before it replaces a reference. In
[`ReplaceAfterDivision`](../../tests/csharp/ExceptionExits.cs), a zero
divisor leaves the ledger pointing to the overdrawn account. The caller
breaks its invariant on that path. The prover skips reference inference
for helpers marked `[Throws]` or `[MustThrow]` because a normal return
can describe a different set of writes.

## Following object references

The prover works with a limited number of objects at a time. By default it can model four
additional objects of each type, on top of the ones you pass in.

A proof with one `Employee` input can therefore follow four distinct
managers and read the last manager's ID. The original employee is already
available as an input. Two properties can refer to the same object, and
separate branches of the graph, meaning the objects reachable through fields, can draw on
the same pool.

If the prover reports `reaches more Employee objects than the 4 modelled`,
the claim remains open. To follow five managers, try this command.

```sh
dotnet prove Specs.dll --object-limit 5
```

- The same setting applies separately to arrays reached through fields,
  with a pool for each element type. Array lengths are unchanged.
- Larger pools can increase time and memory use, because a reference may point
  to any compatible object.
- Raising the limit alone cannot prove that every reporting chain of arbitrary length is
  acyclic, meaning that nobody is their own manager at some level.

## Runtime types

A variable's declared type can differ from the object's type at run time. To check a call
or a `switch`, the prover needs to know which types are possible. A type is **closed**
when the full list is known, and **open** when other types could appear.

### Closed classes

A `closed class` is taken as closed because C# 15 marks its constructors
`[CompilerFeatureRequired("ClosedClasses")]`, which C# 11 and later (and VB) refuse to call. A class derived from it by
an older compiler, or in IL, is outside what is checked.

### Interfaces and base classes

[Interface contracts](../topics/type-contracts.md#interface-contracts) check the implementations
in the specs assembly. [Base class invariants](../topics/type-contracts.md#inherited-invariants)
apply to derived objects as well. Check the entire hierarchy together.

These types stay open:

| Type | Why |
| --- | --- |
| Interfaces on .NET | `IDynamicInterfaceCastable` and COM can supply implementations at runtime. |
| `Array`, `Enum`, `ValueType`, delegates, `[ComImport]` types and types read from a reference assembly | Their objects can have classes missing from the metadata. |

With zerocore, the core library of ZeroCSharp, the prover can enumerate the implementations
of an internal interface when the assemblies it reads cover the whole hierarchy. Public
interfaces stay open there too.

### C# unions

A C# `union` is a struct holding its case in an `object` field. The prover
checks each case of a `switch`, including boxed struct cases. (Boxing wraps a struct in an
object.)

Use C# 15 with .NET 11. For .NET 10, use a compiler with the preview features,
set `<LangVersion>preview</LangVersion>` and include
[`Union.Support.cs`](../../tests/csharp/Union.Support.cs) in the project.

An explicit [`StateMachine` spec](../topics/state-machines.md#guards-and-data-carrying-states)
can use a C# union for the state, the command or both:

- Each case needs a known layout and a closed set of concrete types.
- The checker includes the empty union, one that holds no case, in the command domain,
  the set of commands it tries.
- It checks the initial state and every reachable successor, including an empty result.
- A boxed default struct is still an instance of its case.

See the [workflow tests](../../tests/histories-data-csharp/Unions.cs).

A raw pointer to a union or to a struct containing it can change which case the union holds.
When the prover sees such a pointer, a pinned reference or a stack address converted to a pointer,
it skips proofs that depend on the union's case list.

### Values of `readonly` fields

For a class argument whose exact type is known, the prover can replay its constructors to learn
the possible values of `readonly` fields, just as it does for an object reached through a field.

It leaves a field unconstrained, so that any value is possible, if an `init` accessor can set it or
code can reinterpret the object as another type. It also withholds these facts if a constructor
cannot be modelled or might expose `this` before it finishes.

## Stack addresses

You can skip this section unless your code uses pointers to local variables.

For the address of a scalar local or argument in the current frame (the method being
checked), native conversion (`conv.u` or `conv.i`) can preserve the memory region and byte
offset. The interpreter, the part of the prover that steps through IL, can follow pointer
addition and subtraction by an integer. It can check indirect reads and writes against the
slot's bounds.

For example, the [stack address checks](../../tests/usage/oracle/Program.cs)
advance an `int*` by one element, move it back and read the original value.

The model has no absolute numeric address for that slot. It skips:

- using the pointer as a number
- passing it to a method
- returning it
- subtracting two such pointers

This support does not extend to `stackalloc` or physical field offsets in a logical struct
layout.
