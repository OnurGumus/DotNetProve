# Find how a business rule gets broken

"No negative counts." "Nobody manages themselves." "Nothing ships before it's
paid for." "One item, one customer." Each rule has an obvious check, and in each
example here the bug gets past it by a different route.

| Route | Example |
| --- | --- |
| Bad input gets through validation | [A negative count passes `let!`](check-computation-expressions.md) · F# |
| Two records describe the same person | [An employee becomes their own manager](check-managers.md) · F# |
| Several commands combine | [A retry lets an unpaid order ship](check-order-history.md) · F# |
| Two callers run at once | [Two customers reserve the last item](check-reservations.md) · C# |

Each example has its own file to run in a
[proof project](index.md#set-up-a-proof-project). For the method behind the
third one, read [Checking business rules](../business-rules.md). For the fourth,
read [Checking concurrent calls](../concurrency.md).
