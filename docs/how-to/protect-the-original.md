# Keep the original unchanged

You copy an object, or pass a collection to a method that should only read it.
Later the original turns out to be different. The result looked right, so a
check of the result alone wouldn't notice.

Both examples on this page find the change by comparing the original before and
after the call.

- [Check ownership of a copy](check-ownership.md) (C# and F#): a draft and the
  original quote share one line.
- [Keep the original applications](check-hashset.md) (C#): a set calculation
  removes people from the audit register.

Both use ordinary specs in a [proof project](index.md#set-up-a-proof-project).
To check that a method writes nothing at all, see
[purity](../topics/side-effects.md#checking-purity).
