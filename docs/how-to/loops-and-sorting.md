# Prove a loop and a sorting step

A test of an array method picks a few lengths. A proof has to cover all of them,
so you tell the prover what is true after each pass. These two C# examples show
how, on code small enough to follow by hand.

1. [Prove a loop for every length](prove-a-loop.md). A loop that clears a buffer
   misses the last slot.
2. [Preserve duplicates in a sort](preserve-duplicates.md). The output is in
   order, but one value has replaced another.

Run them in a [proof project](index.md#set-up-a-proof-project). Then
[Prove a loop](../topics/loops.md) covers searches, windows, nested loops and
the invariants DotNetProve finds for you.
