# Transfer benchmark

A complete case requires the original proof and both mutation refutations at both widths.

| Group | Originals proved | Mutations refuted | Complete cases | Process time (s) |
| --- | ---: | ---: | ---: | ---: |
| Arithmetic | 10/10 | 20/20 | 10/10 | 20.883 |
| Arrays | 7/10 | 18/20 | 5/10 | 65.097 |
| Collections | 7/8 | 14/16 | 7/8 | 14.617 |
| Nested loops | 5/8 | 16/16 | 5/8 | 48.754 |
| Lists | 8/8 | 16/16 | 8/8 | 13.226 |
| Trees | 6/6 | 12/12 | 6/6 | 10.034 |
| Total | 43/50 | 96/100 | 41/50 | 172.611 |

Unexpected proofs or refutations at either width occurred in 0 builds.

## Outcomes by build

| Outcome | Original | Fault A | Fault B |
| --- | ---: | ---: | ---: |
| budget expired | 4 | 0 | 0 |
| proved | 43 | 0 | 0 |
| refuted | 0 | 49 | 47 |
| skipped | 1 | 1 | 3 |
| unknown | 2 | 0 | 0 |

A split means the widths disagree. Each width counts separately below.

| Outcome | 32-bit | 64-bit |
| --- | ---: | ---: |
| budget expired | 4 | 4 |
| proved | 43 | 43 |
| refuted | 96 | 96 |
| skipped | 5 | 5 |
| unknown | 2 | 2 |

## Measurements

Prover SHA-256 was `6cc31dde52530dc8206ab51283f7375d5b909f30c296201a037ec187902b5005`.

SDK 11.0.100 on macOS-27.2-arm64-arm-64bit-Mach-O with Z3 version 5.5.0.

Each process had a 12 s proof budget for both widths and a 3 s timeout per solver query. The outer limit was 15 s.
Median wall time was 626.5 ms across 150 processes, including startup. The longest took 12117 ms. The sum of process times was 172.611 s. Two processes could run concurrently.

Each cell gives the 32-bit and 64-bit outcomes, followed by wall time in milliseconds. The two mutations are listed in order in [mutations.json](mutations.json).

| Case | Original | Fault A | Fault B |
| --- | --- | --- | --- |
| SignCompare | proved / proved · 618 | refuted / refuted · 595 | refuted / refuted · 592 |
| SaturatingDifference | proved / proved · 612 | refuted / refuted · 631 | refuted / refuted · 634 |
| LatticePoints | proved / proved · 715 | refuted / refuted · 649 | refuted / refuted · 640 |
| NormalizeHour | proved / proved · 1578 | refuted / refuted · 1645 | refuted / refuted · 721 |
| RoundedQuarter | proved / proved · 664 | refuted / refuted · 652 | refuted / refuted · 687 |
| LowestBit | proved / proved · 605 | refuted / refuted · 620 | refuted / refuted · 597 |
| SameSign | proved / proved · 566 | refuted / refuted · 581 | refuted / refuted · 557 |
| ByteOrder | proved / proved · 575 | refuted / refuted · 597 | refuted / refuted · 592 |
| IsLeap | proved / proved · 617 | refuted / refuted · 589 | refuted / refuted · 732 |
| SecondOfFour | proved / proved · 659 | refuted / refuted · 668 | refuted / refuted · 695 |
| FirstNegative | proved / proved · 704 | refuted / refuted · 847 | skipped / skipped · 838 |
| LastDifferent | proved / proved · 842 | refuted / refuted · 1102 | refuted / refuted · 1095 |
| StrictRise | proved / proved · 1823 | refuted / refuted · 1846 | refuted / refuted · 646 |
| InitialZeros | proved / proved · 729 | refuted / refuted · 789 | skipped / skipped · 717 |
| AnyHighByte | proved / proved · 813 | refuted / refuted · 817 | refuted / refuted · 815 |
| FirstTurnDown | budget expired / budget expired · 12117 | refuted / refuted · 793 | refuted / refuted · 750 |
| CommonEnd | budget expired / budget expired · 12100 | refuted / refuted · 975 | refuted / refuted · 710 |
| AlternatingSigns | proved / proved · 1532 | refuted / refuted · 1711 | refuted / refuted · 1252 |
| MissingSlot | budget expired / budget expired · 12100 | refuted / refuted · 1133 | refuted / refuted · 935 |
| DisjointNeighbors | proved / proved · 1584 | refuted / refuted · 1654 | refuted / refuted · 1328 |
| TogglePair | proved / proved · 606 | refuted / refuted · 598 | refuted / refuted · 612 |
| FreshCount | proved / proved · 623 | refuted / refuted · 626 | refuted / refuted · 607 |
| Relabel | proved / proved · 601 | refuted / refuted · 613 | refuted / refuted · 624 |
| PutIfLarger | proved / proved · 608 | refuted / refuted · 633 | refuted / refuted · 648 |
| PopOr | proved / proved · 601 | refuted / refuted · 643 | refuted / refuted · 607 |
| SwapValues | proved / proved · 606 | refuted / refuted · 643 | refuted / refuted · 639 |
| TailOr | skipped / skipped · 524 | skipped / skipped · 526 | skipped / skipped · 525 |
| DropIfLast | proved / proved · 633 | refuted / refuted · 638 | refuted / refuted · 633 |
| UniqueValues | unknown / unknown · 11102 | refuted / refuted · 654 | refuted / refuted · 659 |
| SharesValue | unknown / unknown · 11472 | refuted / refuted · 758 | refuted / refuted · 701 |
| Symmetric3 | proved / proved · 634 | refuted / refuted · 627 | refuted / refuted · 625 |
| Trace3 | proved / proved · 631 | refuted / refuted · 608 | refuted / refuted · 611 |
| HasZeroRow | proved / proved · 663 | refuted / refuted · 650 | refuted / refuted · 641 |
| CountInversions4 | proved / proved · 695 | refuted / refuted · 698 | refuted / refuted · 641 |
| BinaryIdentity3 | proved / proved · 710 | refuted / refuted · 710 | refuted / refuted · 672 |
| BestWindow3 | budget expired / budget expired · 12109 | refuted / refuted · 627 | refuted / refuted · 856 |
| DropLast | proved / proved · 570 | refuted / refuted · 529 | refuted / refuted · 544 |
| DropSecond | proved / proved · 541 | refuted / refuted · 557 | refuted / refuted · 549 |
| SwapEnds | proved / proved · 534 | refuted / refuted · 549 | refuted / refuted · 546 |
| ReverseThree | proved / proved · 555 | refuted / refuted · 532 | refuted / refuted · 546 |
| OddPositions | proved / proved · 562 | refuted / refuted · 536 | refuted / refuted · 528 |
| SecondToEnd | proved / proved · 592 | refuted / refuted · 564 | refuted / refuted · 553 |
| Penultimate | proved / proved · 590 | refuted / refuted · 549 | refuted / refuted · 551 |
| ThirdFromStart | proved / proved · 540 | refuted / refuted · 558 | refuted / refuted · 551 |
| AllAtLeast | proved / proved · 536 | refuted / refuted · 553 | refuted / refuted · 552 |
| LargestKey | proved / proved · 579 | refuted / refuted · 514 | refuted / refuted · 569 |
| FullBranches | proved / proved · 538 | refuted / refuted · 568 | refuted / refuted · 564 |
| LeafCount | proved / proved · 595 | refuted / refuted · 587 | refuted / refuted · 661 |
| FoldOuter | proved / proved · 577 | refuted / refuted · 557 | refuted / refuted · 534 |
| PromoteRight | proved / proved · 511 | refuted / refuted · 523 | refuted / refuted · 516 |

## Open or unexpected checks

Matching messages are grouped. The raw JSON retains each width and solver profile.

| Case | Builds | Reason |
| --- | --- | --- |
| FirstNegative | FaultB | skipped: loop measure does not decrease at Algorithms::FirstNegative IL_0002 |
| InitialZeros | FaultB | skipped: loop measure does not decrease at Algorithms::InitialZeros IL_0002 |
| FirstTurnDown | Release | skipped: the 12000 ms --budget ended before this check finished |
| CommonEnd | Release | skipped: the 12000 ms --budget ended before this check finished |
| MissingSlot | Release | skipped: the 12000 ms --budget ended before this check finished |
| TailOr | Release, FaultA, FaultB | skipped: a Contract.ForAll whose lambda writes memory |
| UniqueValues | Release | returns false at Proof::CheckUniqueValues: z3 says unknown |
| SharesValue | Release | returns false at Proof::CheckSharesValue: z3 says unknown |
| BestWindow3 | Release | skipped: the 12000 ms --budget ended before this check finished |

## Runtime controls

Counts are calls on the original. Fault columns give the first failing runtime input or an isolated stall. See [runtime inputs](README.md#runtime-inputs).

| Case | Calls | Fault A | Fault B |
| --- | ---: | --- | --- |
| SignCompare | 225 | `0,1` | `0,-2147483648` |
| SaturatingDifference | 225 | `0,-2147483648` | `-2,2147483647` |
| LatticePoints | 225 | `0,0` | `0,2147483647` |
| NormalizeHour | 15 | `0` | `20` |
| RoundedQuarter | 15 | `-2` | `2147483647` |
| LowestBit | 15 | `1` | `1` |
| SameSign | 225 | `0,0` | `-1,-1` |
| ByteOrder | 15 | `-2` | `1` |
| IsLeap | 15 | `0` | `20` |
| SecondOfFour | 50625 | `0,0,1,-1` | `0,0,1,1` |
| FirstNegative | 124 | `[0]` | `[0] (stalled)` |
| LastDifferent | 1860 | `[-1],0` | `[-1],0` |
| StrictRise | 124 | `[-1,-1]` | `[-1,-1]` |
| InitialZeros | 124 | `[-1]` | `[0] (stalled)` |
| AnyHighByte | 124 | `[128,255]` | `[-1]` |
| FirstTurnDown | 124 | `[0,0,-1]` | `[-1,0,0]` |
| CommonEnd | 15004 | `[-1,0],[-1]` | `[-1],[-1]` |
| AlternatingSigns | 124 | `[-1,-1]` | `[-1,-1]` |
| MissingSlot | 325 | `[1]` | `[]` |
| DisjointNeighbors | 124 | `[-1,-1]` | `[-1,-1]` |
| TogglePair | 640 | `[-1],-1,0` | `[],-1,-1` |
| FreshCount | 640 | `[],-1,0` | `[],-1,-1` |
| Relabel | 2560 | `[-1],-1,0,-1` | `[-1],-1,0,-1` |
| PutIfLarger | 640 | `[-1],-1,2` | `[],-1,0` |
| PopOr | 640 | `[-1],-1,0` | `[],-1,-1` |
| SwapValues | 640 | `[-1,0],-1,0` | `[-1],-1,0 (KeyNotFoundException)` |
| TailOr | 160 | `[-1,0],-1` | `[],-1` |
| DropIfLast | 640 | `[-1,0],0,0` | `[-1],-1,-1` |
| UniqueValues | 124 | `[-1,-1]` | `[-1,-1]` |
| SharesValue | 15004 | `[-1],[0]` | `[-1],[]` |
| Symmetric3 | 19684 | `[-1,-1,-1,-1,-1,-1,-1,0,-1]` | `[-1,-1,-1,-1,-1,-1,-1,0,-1]` |
| Trace3 | 19684 | `[-1,-1,-1,-1,-1,-1,-1,-1,0]` | `[2147483647,2147483647,2147483647,2147483647,2147483647,2147483647,2147483647,2147483647,2147483647]` |
| HasZeroRow | 19684 | `[-1,-1,-1,-1,-1,-1,0,0,0]` | `[-1,-1,-1,-1,-1,-1,0,0,0]` |
| CountInversions4 | 81 | `[-1,-1,-1,-1]` | `[-1,-1,0,-1]` |
| BinaryIdentity3 | 19684 | `[0,1,1,1,0,1,1,1,0]` | `[1,0,0,0,1,0,-1,-1,-1]` |
| BestWindow3 | 124 | `[-1,-1,-1]` | `[]` |
| DropLast | 41 | `length 1` | `length 3` |
| DropSecond | 41 | `length 3` | `length 1` |
| SwapEnds | 41 | `length 3` | `length 2` |
| ReverseThree | 41 | `length 3` | `length 4` |
| OddPositions | 41 | `length 3` | `length 2` |
| SecondToEnd | 41 | `length 3` | `length 3` |
| Penultimate | 41 | `length 1` | `length 2` |
| ThirdFromStart | 41 | `length 2` | `length 3` |
| AllAtLeast | 5164 | `-1(.,.),-1` | `0(.,-1(.,.)),0` |
| LargestKey | 1291 | `.` | `-1(.,0(.,.))` |
| FullBranches | 1291 | `-1(-1(.,.),-1(.,-1(.,.)))` | `-1(.,.)` |
| LeafCount | 1291 | `.` | `-1(.,-1(-1(.,.),-1(.,.)))` |
| FoldOuter | 36 | `shape 1` | `shape -7` |
| PromoteRight | 1291 | `-1(.,-1(-1(.,.),.))` | `-1(.,-1(.,.))` |
