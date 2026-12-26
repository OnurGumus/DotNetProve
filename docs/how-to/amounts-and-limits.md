# Check amounts and limits

A calculation can look right, stay within its budget and still be wrong by a
cent or a fee. The two examples on this page write down the exact rule, find an
amount that breaks it and fix the code.

- [Check a rounding rule](check-rounding.md) (C#): a 20% discount stays below
  the total but rounds to the wrong cent.
- [Check a withdrawal limit](check-withdrawals.md) (F#): a fee takes a transfer
  over the daily limit. This one also shows how to read the failure in VS Code
  and save it as a regression test.

Both run in a [proof project](index.md#set-up-a-proof-project). For results too
large for their type, see [integer overflow](../topics/integer-overflow.md).
