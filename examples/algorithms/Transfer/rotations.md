# Transfer benchmark

A complete case requires the original proof and both mutation refutations at both widths.

| Group | Originals proved | Mutations refuted | Complete cases | Process time (s) |
| --- | ---: | ---: | ---: | ---: |
| Arithmetic | 10/10 | 20/20 | 10/10 | 20.705 |
| Arrays | 7/10 | 18/20 | 5/10 | 72.300 |
| Collections | 7/8 | 14/16 | 7/8 | 18.755 |
| Nested loops | 5/8 | 16/16 | 5/8 | 59.821 |
| Lists | 6/8 | 12/16 | 6/8 | 17.963 |
| Trees | 6/6 | 12/12 | 6/6 | 13.377 |
| Total | 41/50 | 92/100 | 39/50 | 202.921 |

Unexpected proofs or refutations at either width occurred in 0 builds.

## Outcomes by build

| Outcome | Original | Fault A | Fault B |
| --- | ---: | ---: | ---: |
| budget expired | 5 | 0 | 0 |
| proved | 41 | 0 | 0 |
| refuted | 0 | 47 | 45 |
| skipped | 3 | 3 | 5 |
| split | 1 | 0 | 0 |

A split means the widths disagree. Each width counts separately below.

| Outcome | 32-bit | 64-bit |
| --- | ---: | ---: |
| budget expired | 5 | 6 |
| proved | 41 | 41 |
| refuted | 92 | 92 |
| skipped | 11 | 11 |
| unknown | 1 | 0 |

## Measurements

Prover SHA-256 was `ecaf9bec714b40f5b119c818949eb59cf7e018b7632363716b37394c176410c4`.

SDK 11.0.100 on macOS-27.2-arm64-arm-64bit-Mach-O with Z3 version 5.5.0.

Each process had a 12 s proof budget for both widths and a 3 s timeout per solver query. The outer limit was 15 s.
Median wall time was 783 ms across 150 processes, including startup. The longest took 12165 ms. The sum of process times was 202.921 s. Two processes could run concurrently.

Each cell gives the 32-bit and 64-bit outcomes, followed by wall time in milliseconds. The two mutations are listed in order in [mutations.json](mutations.json).

| Case | Original | Fault A | Fault B |
| --- | --- | --- | --- |
| SignCompare | proved / proved · 612 | refuted / refuted · 613 | refuted / refuted · 614 |
| SaturatingDifference | proved / proved · 662 | refuted / refuted · 619 | refuted / refuted · 600 |
| LatticePoints | proved / proved · 654 | refuted / refuted · 653 | refuted / refuted · 614 |
| NormalizeHour | proved / proved · 1464 | refuted / refuted · 1574 | refuted / refuted · 671 |
| RoundedQuarter | proved / proved · 643 | refuted / refuted · 643 | refuted / refuted · 650 |
| LowestBit | proved / proved · 580 | refuted / refuted · 560 | refuted / refuted · 584 |
| SameSign | proved / proved · 572 | refuted / refuted · 556 | refuted / refuted · 569 |
| ByteOrder | proved / proved · 590 | refuted / refuted · 629 | refuted / refuted · 625 |
| IsLeap | proved / proved · 613 | refuted / refuted · 645 | refuted / refuted · 766 |
| SecondOfFour | proved / proved · 743 | refuted / refuted · 682 | refuted / refuted · 705 |
| FirstNegative | proved / proved · 807 | refuted / refuted · 945 | skipped / skipped · 866 |
| LastDifferent | proved / proved · 804 | refuted / refuted · 1229 | refuted / refuted · 1158 |
| StrictRise | proved / proved · 1907 | refuted / refuted · 1832 | refuted / refuted · 683 |
| InitialZeros | proved / proved · 745 | refuted / refuted · 815 | skipped / skipped · 739 |
| AnyHighByte | proved / proved · 877 | refuted / refuted · 868 | refuted / refuted · 841 |
| FirstTurnDown | budget expired / budget expired · 12109 | refuted / refuted · 844 | refuted / refuted · 903 |
| CommonEnd | budget expired / budget expired · 12165 | refuted / refuted · 1225 | refuted / refuted · 934 |
| AlternatingSigns | proved / proved · 2006 | refuted / refuted · 2045 | refuted / refuted · 1591 |
| MissingSlot | budget expired / budget expired · 12165 | refuted / refuted · 1484 | refuted / refuted · 1926 |
| DisjointNeighbors | proved / proved · 2878 | refuted / refuted · 2813 | refuted / refuted · 2096 |
| TogglePair | proved / proved · 850 | refuted / refuted · 1005 | refuted / refuted · 887 |
| FreshCount | proved / proved · 831 | refuted / refuted · 852 | refuted / refuted · 854 |
| Relabel | proved / proved · 702 | refuted / refuted · 805 | refuted / refuted · 886 |
| PutIfLarger | proved / proved · 780 | refuted / refuted · 856 | refuted / refuted · 735 |
| PopOr | proved / proved · 796 | refuted / refuted · 821 | refuted / refuted · 783 |
| SwapValues | proved / proved · 795 | refuted / refuted · 760 | refuted / refuted · 708 |
| TailOr | skipped / skipped · 599 | skipped / skipped · 614 | skipped / skipped · 621 |
| DropIfLast | proved / proved · 747 | refuted / refuted · 712 | refuted / refuted · 756 |
| UniqueValues | unknown / budget expired · 12071 | refuted / refuted · 729 | refuted / refuted · 783 |
| SharesValue | budget expired / budget expired · 12128 | refuted / refuted · 1054 | refuted / refuted · 994 |
| Symmetric3 | proved / proved · 1204 | refuted / refuted · 966 | refuted / refuted · 1976 |
| Trace3 | proved / proved · 1975 | refuted / refuted · 955 | refuted / refuted · 738 |
| HasZeroRow | proved / proved · 1025 | refuted / refuted · 940 | refuted / refuted · 1053 |
| CountInversions4 | proved / proved · 1363 | refuted / refuted · 1040 | refuted / refuted · 1170 |
| BinaryIdentity3 | proved / proved · 1037 | refuted / refuted · 1083 | refuted / refuted · 1054 |
| BestWindow3 | budget expired / budget expired · 12148 | refuted / refuted · 1054 | refuted / refuted · 1281 |
| DropLast | proved / proved · 696 | refuted / refuted · 787 | refuted / refuted · 779 |
| DropSecond | proved / proved · 793 | refuted / refuted · 718 | refuted / refuted · 763 |
| SwapEnds | proved / proved · 867 | refuted / refuted · 700 | refuted / refuted · 799 |
| ReverseThree | skipped / skipped · 674 | skipped / skipped · 720 | skipped / skipped · 587 |
| OddPositions | skipped / skipped · 625 | skipped / skipped · 615 | skipped / skipped · 594 |
| SecondToEnd | proved / proved · 962 | refuted / refuted · 687 | refuted / refuted · 876 |
| Penultimate | proved / proved · 1048 | refuted / refuted · 678 | refuted / refuted · 739 |
| ThirdFromStart | proved / proved · 722 | refuted / refuted · 755 | refuted / refuted · 779 |
| AllAtLeast | proved / proved · 861 | refuted / refuted · 699 | refuted / refuted · 685 |
| LargestKey | proved / proved · 737 | refuted / refuted · 691 | refuted / refuted · 674 |
| FullBranches | proved / proved · 700 | refuted / refuted · 727 | refuted / refuted · 746 |
| LeafCount | proved / proved · 803 | refuted / refuted · 812 | refuted / refuted · 826 |
| FoldOuter | proved / proved · 665 | refuted / refuted · 696 | refuted / refuted · 759 |
| PromoteRight | proved / proved · 765 | refuted / refuted · 802 | refuted / refuted · 729 |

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
| UniqueValues | Release | returns false at Proof::CheckUniqueValues: z3 says unknown skipped: the 12000 ms --budget ended before this check finished |
| SharesValue | Release | skipped: the 12000 ms --budget ended before this check finished |
| BestWindow3 | Release | skipped: the 12000 ms --budget ended before this check finished |
| ReverseThree | Release, FaultA, FaultB | skipped: unsupported link operation in Algorithms::ReverseThree at IL_0004 |
| OddPositions | Release, FaultA, FaultB | skipped: expected a node snapshot, one transformation and a comparison in a standalone spec |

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
