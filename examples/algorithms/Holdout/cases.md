# Case results

Each pair shows 32-bit then 64-bit verdicts. An expired budget or missing width leaves that check unresolved. Runtime counts are independent of proof verdicts.

## Verdicts

| Case | Original | Faulty | Runtime checks | Faulty failures | First runtime witness |
| --- | --- | --- | ---: | ---: | --- |
| FirstRepeat | proved / proved | refuted / refuted | 3282 | 1778 | `[0,-1]` |
| LastMin | proved / proved | refuted / refuted | 3282 | 2481 | `[-1,-1]` |
| DescendingCut | proved / proved | refuted / refuted | 1089 | 261 | `[-1], -1` |
| Valley | proved / proved | refuted / refuted | 3282 | 2807 | `[-1,0]` |
| LastZero | budget expired / budget expired | budget expired / budget expired | 3282 | 127 | `[0]` |
| Palindrome | budget expired / budget expired | budget expired / budget expired | 3282 | 78 | `[-1,0]` |
| CommonPrefix | unroll limit / unroll limit | unroll limit / unroll limit | 14641 | 6834 | `[-1], [0]` |
| AllEven | unroll limit / unroll limit | refuted / refuted | 3282 | 247 | `[1]` |
| RotateLeft | proved / proved | refuted / refuted | 65 | 63 | `length 2` |
| ReverseTail | skipped / skipped | refuted / refuted | 65 | 63 | `length 2` |
| RemoveFirst | proved / proved | refuted / refuted | 65 | 64 | `length 1` |
| ContainsTree | skipped / skipped | skipped / skipped | 30201 | 5152 | `1.0.., 0` |
| FloorMean | proved / proved | refuted / refuted | 81 | 72 | `-2147483648, -2147483647` |
| UnsignedDistance | proved / proved | refuted / refuted | 81 | 32 | `-2147483648, -2147483647` |
| Overlap | proved / proved | refuted / refuted | 6561 | 489 | `-2147483648, -2147483648, -2147483648, -2147483648` |
| ClampEitherOrder | proved / proved | refuted / refuted | 729 | 168 | `-2, -2147483648, -2147483647` |

### Unresolved checks

Times are in milliseconds. Total includes work outside the three timed phases.

| Case | Build | Bits | Outcome | Total | Symbolic | Loop inference | Solver | Solver calls | Detail |
| --- | --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | --- |
| LastZero | Release | 32 | budget expired | 39720 | 114.424 | 4.369 | 39600.553 | 56 | skipped: the 40000 ms --budget ended before this check finished. Most visited instruction was Algorithms::LastZero(Int32[])Int32 IL_0013 (80 visits). |
| LastZero | Release | 64 | budget expired | 39720 | 111.871 | 4.365 | 39603.108 | 55 | skipped: the 40000 ms --budget ended before this check finished. Most visited instruction was Algorithms::LastZero(Int32[])Int32 IL_0013 (80 visits). |
| Palindrome | Release | 32 | budget expired | 39694 | 110.393 | 5.69 | 39577.798 | 53 | skipped: the 40000 ms --budget ended before this check finished. Most visited instruction was Algorithms::Palindrome(Int32[])Boolean IL_001c (48 visits). |
| Palindrome | Release | 64 | budget expired | 39695 | 129.471 | 5.69 | 39558.734 | 53 | skipped: the 40000 ms --budget ended before this check finished. Most visited instruction was Algorithms::Palindrome(Int32[])Boolean IL_001c (48 visits). |
| CommonPrefix | Release | 32 | unroll limit | 8933 | 259.704 | 4.216 | 8625.73 | 211 | a loop still runs after 160 rounds at Algorithms::CommonPrefix IL_0008. Most visited instruction was Algorithms::CommonPrefix(Int32[],Int32[])Int32 IL_0008 (161 visits). |
| CommonPrefix | Release | 64 | unroll limit | 8942 | 217.914 | 4.221 | 8705.113 | 211 | a loop still runs after 160 rounds at Algorithms::CommonPrefix IL_0008. Most visited instruction was Algorithms::CommonPrefix(Int32[],Int32[])Int32 IL_0008 (161 visits). |
| AllEven | Release | 32 | unroll limit | 14056 | 179.638 | 2.904 | 13837.168 | 172 | a loop still runs after 160 rounds at Algorithms::AllEven IL_0013. Most visited instruction was Algorithms::AllEven(Int32[])Boolean IL_0013 (161 visits). |
| AllEven | Release | 64 | unroll limit | 13673 | 185.17 | 2.908 | 13455.541 | 172 | a loop still runs after 160 rounds at Algorithms::AllEven IL_0013. Most visited instruction was Algorithms::AllEven(Int32[])Boolean IL_0013 (161 visits). |
| ReverseTail | Release | 32 | skipped | 40 | 38.666 | 0 | 0 | 0 | skipped: expected a read-only walk before rearranging chain segments |
| ReverseTail | Release | 64 | skipped | 31 | 30.661 | 0 | 0 | 0 | skipped: expected a read-only walk before rearranging chain segments |
| ContainsTree | Release | 32 | skipped | 17 | 15.924 | 0 | 0 | 0 | skipped: expected a node snapshot, one transformation and a comparison in a standalone spec |
| ContainsTree | Release | 64 | skipped | 17 | 15.926 | 0 | 0 | 0 | skipped: expected a node snapshot, one transformation and a comparison in a standalone spec |
| LastZero | Mutant | 32 | budget expired | 39718 | 113.463 | 4.319 | 39599.51 | 55 | skipped: the 40000 ms --budget ended before this check finished. Most visited instruction was Algorithms::LastZero(Int32[])Int32 IL_0013 (80 visits). |
| LastZero | Mutant | 64 | budget expired | 39724 | 107.629 | 4.358 | 39611.775 | 55 | skipped: the 40000 ms --budget ended before this check finished. Most visited instruction was Algorithms::LastZero(Int32[])Int32 IL_0013 (80 visits). |
| Palindrome | Mutant | 32 | budget expired | 39681 | 123.573 | 5.171 | 39551.428 | 51 | skipped: the 40000 ms --budget ended before this check finished. Most visited instruction was Algorithms::Palindrome(Int32[])Boolean IL_001c (48 visits). |
| Palindrome | Mutant | 64 | budget expired | 39684 | 118.53 | 5.167 | 39560.297 | 52 | skipped: the 40000 ms --budget ended before this check finished. Most visited instruction was Algorithms::Palindrome(Int32[])Boolean IL_001c (48 visits). |
| CommonPrefix | Mutant | 32 | unroll limit | 12630 | 342.708 | 4.756 | 12236.359 | 211 | a loop still runs after 160 rounds at Algorithms::CommonPrefix IL_0008. Most visited instruction was Algorithms::CommonPrefix(Int32[],Int32[])Int32 IL_0008 (161 visits). |
| CommonPrefix | Mutant | 64 | unroll limit | 14881 | 326.184 | 4.745 | 14527.403 | 211 | a loop still runs after 160 rounds at Algorithms::CommonPrefix IL_0008. Most visited instruction was Algorithms::CommonPrefix(Int32[],Int32[])Int32 IL_0008 (161 visits). |
| ContainsTree | Mutant | 32 | skipped | 28 | 27.087 | 0 | 0 | 0 | skipped: expected a node snapshot, one transformation and a comparison in a standalone spec |
| ContainsTree | Mutant | 64 | skipped | 26 | 26.452 | 0 | 0 | 0 | skipped: expected a node snapshot, one transformation and a comparison in a standalone spec |

## Spec size

Counts use the original proof file. Statements count semicolons in each spec body.

| Case | Assumptions | Statements |
| --- | ---: | ---: |
| FirstRepeat | 0 | 2 |
| LastMin | 0 | 3 |
| DescendingCut | 1 | 3 |
| Valley | 0 | 3 |
| LastZero | 0 | 2 |
| Palindrome | 0 | 1 |
| CommonPrefix | 0 | 2 |
| AllEven | 0 | 1 |
| RotateLeft | 1 | 3 |
| ReverseTail | 1 | 3 |
| RemoveFirst | 1 | 3 |
| ContainsTree | 1 | 3 |
| FloorMean | 0 | 3 |
| UnsignedDistance | 0 | 2 |
| Overlap | 0 | 1 |
| ClampEitherOrder | 0 | 4 |
