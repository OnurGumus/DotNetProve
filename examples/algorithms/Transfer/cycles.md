# Transfer benchmark

A complete case requires the original proof and both mutation refutations at both widths.

| Group | Originals proved | Mutations refuted | Complete cases | Process time (s) |
| --- | ---: | ---: | ---: | ---: |
| Arithmetic | 10/10 | 20/20 | 10/10 | 24.395 |
| Arrays | 10/10 | 20/20 | 10/10 | 47.088 |
| Collections | 8/8 | 16/16 | 8/8 | 15.586 |
| Nested loops | 8/8 | 16/16 | 8/8 | 25.085 |
| Lists | 8/8 | 16/16 | 8/8 | 14.239 |
| Trees | 6/6 | 12/12 | 6/6 | 11.834 |
| Total | 50/50 | 100/100 | 50/50 | 138.227 |

Unexpected proofs or refutations at either width occurred in 0 builds.

## Outcomes by build

| Outcome | Original | Fault A | Fault B |
| --- | ---: | ---: | ---: |
| proved | 50 | 0 | 0 |
| refuted | 0 | 50 | 50 |

A split means the widths disagree. Each width counts separately below.

| Outcome | 32-bit | 64-bit |
| --- | ---: | ---: |
| proved | 50 | 50 |
| refuted | 100 | 100 |

## Measurements

Prover SHA-256 was `73abb7b81767b4a37d618c5ffef19f8b616073292e12fd4f73f38fd9120eb4c8`.

SDK 11.0.100 on macOS-27.2-arm64-arm-64bit-Mach-O with Z3 version 5.5.0.

Each process had a 12 s proof budget for both widths and a 3 s timeout per solver query. The outer limit was 15 s.
Median wall time was 702 ms across 150 processes, including startup. The longest took 4036 ms. The sum of process times was 138.227 s. Two processes could run concurrently.

Each cell gives the 32-bit and 64-bit outcomes, followed by wall time in milliseconds. The two mutations are listed in order in [mutations.json](mutations.json).

| Case | Original | Fault A | Fault B |
| --- | --- | --- | --- |
| SignCompare | proved / proved · 674 | refuted / refuted · 678 | refuted / refuted · 670 |
| SaturatingDifference | proved / proved · 628 | refuted / refuted · 632 | refuted / refuted · 682 |
| LatticePoints | proved / proved · 708 | refuted / refuted · 838 | refuted / refuted · 787 |
| NormalizeHour | proved / proved · 1686 | refuted / refuted · 1845 | refuted / refuted · 835 |
| RoundedQuarter | proved / proved · 1125 | refuted / refuted · 1051 | refuted / refuted · 896 |
| LowestBit | proved / proved · 788 | refuted / refuted · 703 | refuted / refuted · 651 |
| SameSign | proved / proved · 780 | refuted / refuted · 764 | refuted / refuted · 664 |
| ByteOrder | proved / proved · 642 | refuted / refuted · 649 | refuted / refuted · 664 |
| IsLeap | proved / proved · 625 | refuted / refuted · 718 | refuted / refuted · 814 |
| SecondOfFour | proved / proved · 748 | refuted / refuted · 700 | refuted / refuted · 750 |
| FirstNegative | proved / proved · 839 | refuted / refuted · 904 | refuted / refuted · 886 |
| LastDifferent | proved / proved · 794 | refuted / refuted · 951 | refuted / refuted · 1000 |
| StrictRise | proved / proved · 2110 | refuted / refuted · 998 | refuted / refuted · 916 |
| InitialZeros | proved / proved · 879 | refuted / refuted · 942 | refuted / refuted · 942 |
| AnyHighByte | proved / proved · 1053 | refuted / refuted · 991 | refuted / refuted · 945 |
| FirstTurnDown | proved / proved · 4036 | refuted / refuted · 3816 | refuted / refuted · 3348 |
| CommonEnd | proved / proved · 2607 | refuted / refuted · 1358 | refuted / refuted · 1229 |
| AlternatingSigns | proved / proved · 2382 | refuted / refuted · 1240 | refuted / refuted · 1238 |
| MissingSlot | proved / proved · 2425 | refuted / refuted · 1857 | refuted / refuted · 2304 |
| DisjointNeighbors | proved / proved · 1898 | refuted / refuted · 1122 | refuted / refuted · 1078 |
| TogglePair | proved / proved · 634 | refuted / refuted · 615 | refuted / refuted · 607 |
| FreshCount | proved / proved · 583 | refuted / refuted · 623 | refuted / refuted · 614 |
| Relabel | proved / proved · 634 | refuted / refuted · 649 | refuted / refuted · 691 |
| PutIfLarger | proved / proved · 659 | refuted / refuted · 727 | refuted / refuted · 660 |
| PopOr | proved / proved · 674 | refuted / refuted · 656 | refuted / refuted · 665 |
| SwapValues | proved / proved · 657 | refuted / refuted · 676 | refuted / refuted · 653 |
| TailOr | proved / proved · 626 | refuted / refuted · 672 | refuted / refuted · 655 |
| DropIfLast | proved / proved · 657 | refuted / refuted · 666 | refuted / refuted · 633 |
| UniqueValues | proved / proved · 1428 | refuted / refuted · 755 | refuted / refuted · 697 |
| SharesValue | proved / proved · 2157 | refuted / refuted · 2632 | refuted / refuted · 2293 |
| Symmetric3 | proved / proved · 712 | refuted / refuted · 953 | refuted / refuted · 781 |
| Trace3 | proved / proved · 801 | refuted / refuted · 756 | refuted / refuted · 778 |
| HasZeroRow | proved / proved · 826 | refuted / refuted · 767 | refuted / refuted · 750 |
| CountInversions4 | proved / proved · 797 | refuted / refuted · 758 | refuted / refuted · 708 |
| BinaryIdentity3 | proved / proved · 787 | refuted / refuted · 782 | refuted / refuted · 780 |
| BestWindow3 | proved / proved · 1661 | refuted / refuted · 700 | refuted / refuted · 1026 |
| DropLast | proved / proved · 730 | refuted / refuted · 647 | refuted / refuted · 646 |
| DropSecond | proved / proved · 698 | refuted / refuted · 701 | refuted / refuted · 611 |
| SwapEnds | proved / proved · 598 | refuted / refuted · 540 | refuted / refuted · 540 |
| ReverseThree | proved / proved · 592 | refuted / refuted · 593 | refuted / refuted · 523 |
| OddPositions | proved / proved · 545 | refuted / refuted · 561 | refuted / refuted · 597 |
| SecondToEnd | proved / proved · 593 | refuted / refuted · 555 | refuted / refuted · 530 |
| Penultimate | proved / proved · 557 | refuted / refuted · 533 | refuted / refuted · 578 |
| ThirdFromStart | proved / proved · 566 | refuted / refuted · 591 | refuted / refuted · 614 |
| AllAtLeast | proved / proved · 603 | refuted / refuted · 662 | refuted / refuted · 707 |
| LargestKey | proved / proved · 734 | refuted / refuted · 677 | refuted / refuted · 661 |
| FullBranches | proved / proved · 767 | refuted / refuted · 683 | refuted / refuted · 678 |
| LeafCount | proved / proved · 696 | refuted / refuted · 646 | refuted / refuted · 634 |
| FoldOuter | proved / proved · 605 | refuted / refuted · 718 | refuted / refuted · 571 |
| PromoteRight | proved / proved · 599 | refuted / refuted · 602 | refuted / refuted · 591 |

## Open or unexpected checks

Matching messages are grouped. The raw JSON retains each width and solver profile.

| Case | Builds | Reason |
| --- | --- | --- |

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
