# Transfer benchmark

A complete case requires the original proof and both mutation refutations at both widths.

| Group | Originals proved | Mutations refuted | Complete cases | Process time (s) |
| --- | ---: | ---: | ---: | ---: |
| Arithmetic | 10/10 | 20/20 | 10/10 | 25.756 |
| Arrays | 10/10 | 18/20 | 8/10 | 76.102 |
| Collections | 8/8 | 16/16 | 8/8 | 16.885 |
| Nested loops | 8/8 | 16/16 | 8/8 | 27.011 |
| Lists | 8/8 | 16/16 | 8/8 | 14.719 |
| Trees | 6/6 | 12/12 | 6/6 | 9.731 |
| Total | 50/50 | 98/100 | 48/50 | 170.204 |

Unexpected proofs or refutations at either width occurred in 0 builds.

## Outcomes by build

| Outcome | Original | Fault A | Fault B |
| --- | ---: | ---: | ---: |
| proved | 50 | 0 | 0 |
| refuted | 0 | 50 | 48 |
| skipped | 0 | 0 | 2 |

A split means the widths disagree. Each width counts separately below.

| Outcome | 32-bit | 64-bit |
| --- | ---: | ---: |
| proved | 50 | 50 |
| refuted | 98 | 98 |
| skipped | 2 | 2 |

## Measurements

Prover SHA-256 was `41ce5d6bc3b4bc586b9b194ffa988d95f077c19a309366c2bf8d9026be4f8cb8`.

SDK 11.0.100 on macOS-27.2-arm64-arm-64bit-Mach-O with Z3 version 5.5.0.

Each process had a 12 s proof budget for both widths and a 3 s timeout per solver query. The outer limit was 15 s.
Median wall time was 743 ms across 150 processes, including startup. The longest took 10789 ms. The sum of process times was 170.204 s. Two processes could run concurrently.

Each cell gives the 32-bit and 64-bit outcomes, followed by wall time in milliseconds. The two mutations are listed in order in [mutations.json](mutations.json).

| Case | Original | Fault A | Fault B |
| --- | --- | --- | --- |
| SignCompare | proved / proved · 771 | refuted / refuted · 771 | refuted / refuted · 780 |
| SaturatingDifference | proved / proved · 672 | refuted / refuted · 754 | refuted / refuted · 734 |
| LatticePoints | proved / proved · 796 | refuted / refuted · 928 | refuted / refuted · 790 |
| NormalizeHour | proved / proved · 2119 | refuted / refuted · 2272 | refuted / refuted · 801 |
| RoundedQuarter | proved / proved · 901 | refuted / refuted · 775 | refuted / refuted · 708 |
| LowestBit | proved / proved · 742 | refuted / refuted · 626 | refuted / refuted · 792 |
| SameSign | proved / proved · 734 | refuted / refuted · 714 | refuted / refuted · 770 |
| ByteOrder | proved / proved · 738 | refuted / refuted · 675 | refuted / refuted · 663 |
| IsLeap | proved / proved · 672 | refuted / refuted · 721 | refuted / refuted · 896 |
| SecondOfFour | proved / proved · 751 | refuted / refuted · 835 | refuted / refuted · 855 |
| FirstNegative | proved / proved · 963 | refuted / refuted · 1133 | skipped / skipped · 983 |
| LastDifferent | proved / proved · 883 | refuted / refuted · 1158 | refuted / refuted · 1143 |
| StrictRise | proved / proved · 2164 | refuted / refuted · 1817 | refuted / refuted · 759 |
| InitialZeros | proved / proved · 843 | refuted / refuted · 1112 | skipped / skipped · 819 |
| AnyHighByte | proved / proved · 1187 | refuted / refuted · 1240 | refuted / refuted · 1114 |
| FirstTurnDown | proved / proved · 2959 | refuted / refuted · 7549 | refuted / refuted · 8923 |
| CommonEnd | proved / proved · 3284 | refuted / refuted · 2063 | refuted / refuted · 1438 |
| AlternatingSigns | proved / proved · 1996 | refuted / refuted · 2435 | refuted / refuted · 1782 |
| MissingSlot | proved / proved · 3437 | refuted / refuted · 10789 | refuted / refuted · 5993 |
| DisjointNeighbors | proved / proved · 2307 | refuted / refuted · 1964 | refuted / refuted · 1865 |
| TogglePair | proved / proved · 817 | refuted / refuted · 790 | refuted / refuted · 738 |
| FreshCount | proved / proved · 744 | refuted / refuted · 701 | refuted / refuted · 724 |
| Relabel | proved / proved · 776 | refuted / refuted · 804 | refuted / refuted · 768 |
| PutIfLarger | proved / proved · 696 | refuted / refuted · 760 | refuted / refuted · 698 |
| PopOr | proved / proved · 640 | refuted / refuted · 706 | refuted / refuted · 651 |
| SwapValues | proved / proved · 631 | refuted / refuted · 604 | refuted / refuted · 607 |
| TailOr | proved / proved · 637 | refuted / refuted · 671 | refuted / refuted · 653 |
| DropIfLast | proved / proved · 679 | refuted / refuted · 695 | refuted / refuted · 695 |
| UniqueValues | proved / proved · 1543 | refuted / refuted · 755 | refuted / refuted · 809 |
| SharesValue | proved / proved · 2851 | refuted / refuted · 3237 | refuted / refuted · 2017 |
| Symmetric3 | proved / proved · 703 | refuted / refuted · 787 | refuted / refuted · 681 |
| Trace3 | proved / proved · 654 | refuted / refuted · 689 | refuted / refuted · 696 |
| HasZeroRow | proved / proved · 847 | refuted / refuted · 888 | refuted / refuted · 873 |
| CountInversions4 | proved / proved · 859 | refuted / refuted · 898 | refuted / refuted · 787 |
| BinaryIdentity3 | proved / proved · 954 | refuted / refuted · 834 | refuted / refuted · 758 |
| BestWindow3 | proved / proved · 2035 | refuted / refuted · 788 | refuted / refuted · 1068 |
| DropLast | proved / proved · 668 | refuted / refuted · 619 | refuted / refuted · 683 |
| DropSecond | proved / proved · 647 | refuted / refuted · 645 | refuted / refuted · 629 |
| SwapEnds | proved / proved · 582 | refuted / refuted · 575 | refuted / refuted · 678 |
| ReverseThree | proved / proved · 819 | refuted / refuted · 672 | refuted / refuted · 634 |
| OddPositions | proved / proved · 635 | refuted / refuted · 637 | refuted / refuted · 641 |
| SecondToEnd | proved / proved · 629 | refuted / refuted · 570 | refuted / refuted · 511 |
| Penultimate | proved / proved · 539 | refuted / refuted · 533 | refuted / refuted · 549 |
| ThirdFromStart | proved / proved · 568 | refuted / refuted · 536 | refuted / refuted · 520 |
| AllAtLeast | proved / proved · 550 | refuted / refuted · 522 | refuted / refuted · 501 |
| LargestKey | proved / proved · 542 | refuted / refuted · 542 | refuted / refuted · 520 |
| FullBranches | proved / proved · 559 | refuted / refuted · 522 | refuted / refuted · 517 |
| LeafCount | proved / proved · 534 | refuted / refuted · 538 | refuted / refuted · 565 |
| FoldOuter | proved / proved · 529 | refuted / refuted · 553 | refuted / refuted · 567 |
| PromoteRight | proved / proved · 559 | refuted / refuted · 552 | refuted / refuted · 559 |

## Open or unexpected checks

Matching messages are grouped. The raw JSON retains each width and solver profile.

| Case | Builds | Reason |
| --- | --- | --- |
| FirstNegative | FaultB | skipped: loop measure does not decrease at Algorithms::FirstNegative IL_0002 |
| InitialZeros | FaultB | skipped: loop measure does not decrease at Algorithms::InitialZeros IL_0002 |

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
