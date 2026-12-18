# Case results

Each pair shows 32-bit then 64-bit verdicts. A wall timeout leaves both unresolved. Runtime counts are independent of proof verdicts.

## Verdicts

| Case | Original | Faulty | Runtime checks | Faulty failures | First runtime witness |
| --- | --- | --- | ---: | ---: | --- |
| Middle | proved / proved | refuted / refuted | 3283 | 820 | `[-1,-1]` |
| SwapPairs | skipped / skipped | skipped / skipped | 3283 | 3241 | `[-1,-1,-1,-1]` |
| Partition | skipped / skipped | skipped / skipped | 9849 | 8498 | `[0,-1], pivot=-1` |
| RotateOne | proved / proved | refuted / refuted | 3283 | 3279 | `[-1,-1]` |
| InsertionSort | proved / proved | refuted / refuted | 3283 | 3261 | `[-1,0]` |
| Search | skipped / skipped | skipped / skipped | 10040 | 1275 | `x.., key=0` |
| Insert | skipped / skipped | skipped / skipped | 10040 | 4081 | `x.., key=0` |
| Flatten | skipped / skipped | skipped / skipped | 626 | 498 | `xx.x...` |
| FirstDescent | wall timeout | wall timeout | 3283 | 1496 | `[-1,-1]` |
| RightmostMax | wall timeout | wall timeout | 3283 | 2482 | `[-1,-1]` |
| LowerBound | wall timeout | wall timeout | 610 | 257 | `[-1], key=-1` |
| Peak | wall timeout | wall timeout | 3283 | 2807 | `[-1,0]` |
| Median | proved / proved | refuted / refuted | 729 | 204 | `-2147483647, -2147483647, -2147483648` |
| SaturatingAdd | proved / proved | refuted / refuted | 81 | 20 | `-2147483648, -2147483648` |
| Reverse (control) | proved / proved | refuted / refuted | 3283 | 3279 | `[-1,-1]` |
| Mirror (control) | proved / proved | refuted / refuted | 626 | 572 | `x.x.x..` |
| Remove (control) | proved / proved | refuted / refuted | 50 | 7 | `size=0, i=0 (ArgumentOutOfRangeException)` |
| Move (control) | proved / proved | refuted / refuted | 175 | 70 | `size=2, same=True, i=0, j=1` |

## Assisted

| Case | Original | Faulty | Runtime checks | Faulty failures | First runtime witness |
| --- | --- | --- | ---: | ---: | --- |
| FirstDescent | proved / proved | refuted / refuted | — | — | — |
| RightmostMax | skipped / skipped | skipped / skipped | — | — | — |
| LowerBound | unknown / unknown | unknown / unknown | — | — | — |
| Peak | proved / proved | refuted / refuted | — | — | — |

## Syntax

| Case | Original | Faulty | Runtime checks | Faulty failures | First runtime witness |
| --- | --- | --- | ---: | ---: | --- |
| Reverse (control) | proved / proved | refuted / refuted | — | — | — |
| Mirror (control) | proved / proved | refuted / refuted | — | — | — |

## Spec size

Counts use the original proof file. Statements count semicolons in each spec body. The preorder helper is separate.

| Case | Assumptions | Statements |
| --- | ---: | ---: |
| Middle | 1 | 3 |
| SwapPairs | 1 | 4 |
| Partition | 1 | 3 |
| RotateOne | 1 | 3 |
| InsertionSort | 1 | 4 |
| Search | 2 | 4 |
| Insert | 2 | 6 |
| Flatten | 1 | 6 |
| FirstDescent | 0 | 3 |
| RightmostMax | 0 | 3 |
| LowerBound | 1 | 3 |
| Peak | 0 | 3 |
| Median | 0 | 2 |
| SaturatingAdd | 0 | 3 |
| Reverse | 1 | 3 |
| Mirror | 1 | 3 |
| Remove | 1 | 4 |
| Move | 2 | 5 |
