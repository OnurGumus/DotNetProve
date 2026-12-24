# Transfer benchmark

A complete case requires the original proof and both mutation refutations at both widths.

| Group | Originals proved | Mutations refuted | Complete cases | Process time (s) |
| --- | ---: | ---: | ---: | ---: |
| Arithmetic | 10/10 | 20/20 | 10/10 | 43.424 |
| Arrays | 7/10 | 18/20 | 5/10 | 95.704 |
| Collections | 7/8 | 14/16 | 7/8 | 20.942 |
| Nested loops | 5/8 | 16/16 | 5/8 | 61.010 |
| Lists | 6/8 | 12/16 | 6/8 | 20.987 |
| Trees | 1/6 | 2/12 | 1/6 | 15.574 |
| Total | 36/50 | 82/100 | 34/50 | 257.641 |

Unexpected proofs or refutations at either width occurred in 0 builds.

## Outcomes by build

| Outcome | Original | Fault A | Fault B |
| --- | ---: | ---: | ---: |
| budget expired | 6 | 0 | 0 |
| proved | 36 | 0 | 0 |
| refuted | 0 | 42 | 40 |
| skipped | 8 | 8 | 10 |

A split means the widths disagree. Each width counts separately below.

| Outcome | 32-bit | 64-bit |
| --- | ---: | ---: |
| budget expired | 6 | 6 |
| proved | 36 | 36 |
| refuted | 82 | 82 |
| skipped | 26 | 26 |

## Measurements

Prover SHA-256 was `4d01d05d9faa28ff67570a1745f27b3da9a6fd189a48dc26ceecb948f3480935`.

SDK 11.0.100 on macOS-27.2-arm64-arm-64bit-Mach-O with Z3 version 5.5.0.

Each process had a 12 s proof budget for both widths and a 3 s timeout per solver query. The outer limit was 15 s.
Median wall time was 1062.5 ms across 150 processes, including startup. The longest took 12230 ms. The sum of process times was 257.641 s. Two processes could run concurrently.

Each cell gives the 32-bit and 64-bit outcomes, followed by wall time in milliseconds. The two mutations are listed in order in [mutations.json](mutations.json).

| Case | Original | Fault A | Fault B |
| --- | --- | --- | --- |
| SignCompare | proved / proved · 1041 | refuted / refuted · 1245 | refuted / refuted · 1368 |
| SaturatingDifference | proved / proved · 1221 | refuted / refuted · 1520 | refuted / refuted · 1462 |
| LatticePoints | proved / proved · 1508 | refuted / refuted · 1464 | refuted / refuted · 1444 |
| NormalizeHour | proved / proved · 3647 | refuted / refuted · 3302 | refuted / refuted · 1365 |
| RoundedQuarter | proved / proved · 1804 | refuted / refuted · 1670 | refuted / refuted · 1425 |
| LowestBit | proved / proved · 1195 | refuted / refuted · 1075 | refuted / refuted · 1033 |
| SameSign | proved / proved · 985 | refuted / refuted · 1093 | refuted / refuted · 1177 |
| ByteOrder | proved / proved · 1376 | refuted / refuted · 1428 | refuted / refuted · 1135 |
| IsLeap | proved / proved · 1386 | refuted / refuted · 1186 | refuted / refuted · 1227 |
| SecondOfFour | proved / proved · 1087 | refuted / refuted · 1289 | refuted / refuted · 1266 |
| FirstNegative | proved / proved · 1312 | refuted / refuted · 1527 | skipped / skipped · 1419 |
| LastDifferent | proved / proved · 1549 | refuted / refuted · 2582 | refuted / refuted · 2801 |
| StrictRise | proved / proved · 3527 | refuted / refuted · 3001 | refuted / refuted · 1042 |
| InitialZeros | proved / proved · 1205 | refuted / refuted · 1340 | skipped / skipped · 1261 |
| AnyHighByte | proved / proved · 1198 | refuted / refuted · 1149 | refuted / refuted · 1205 |
| FirstTurnDown | budget expired / budget expired · 12149 | refuted / refuted · 1274 | refuted / refuted · 1459 |
| CommonEnd | budget expired / budget expired · 12181 | refuted / refuted · 1818 | refuted / refuted · 1603 |
| AlternatingSigns | proved / proved · 3483 | refuted / refuted · 3709 | refuted / refuted · 2825 |
| MissingSlot | budget expired / budget expired · 12230 | refuted / refuted · 2611 | refuted / refuted · 2578 |
| DisjointNeighbors | proved / proved · 4449 | refuted / refuted · 3954 | refuted / refuted · 3263 |
| TogglePair | proved / proved · 1043 | refuted / refuted · 1004 | refuted / refuted · 858 |
| FreshCount | proved / proved · 798 | refuted / refuted · 816 | refuted / refuted · 828 |
| Relabel | proved / proved · 870 | refuted / refuted · 887 | refuted / refuted · 850 |
| PutIfLarger | proved / proved · 864 | refuted / refuted · 927 | refuted / refuted · 877 |
| PopOr | proved / proved · 823 | refuted / refuted · 817 | refuted / refuted · 851 |
| SwapValues | proved / proved · 893 | refuted / refuted · 911 | refuted / refuted · 976 |
| TailOr | skipped / skipped · 744 | skipped / skipped · 723 | skipped / skipped · 753 |
| DropIfLast | proved / proved · 879 | refuted / refuted · 983 | refuted / refuted · 967 |
| UniqueValues | budget expired / budget expired · 12217 | refuted / refuted · 947 | refuted / refuted · 917 |
| SharesValue | budget expired / budget expired · 12143 | refuted / refuted · 1420 | refuted / refuted · 1126 |
| Symmetric3 | proved / proved · 1004 | refuted / refuted · 954 | refuted / refuted · 1071 |
| Trace3 | proved / proved · 898 | refuted / refuted · 885 | refuted / refuted · 1018 |
| HasZeroRow | proved / proved · 1224 | refuted / refuted · 1234 | refuted / refuted · 1089 |
| CountInversions4 | proved / proved · 1172 | refuted / refuted · 1119 | refuted / refuted · 975 |
| BinaryIdentity3 | proved / proved · 1062 | refuted / refuted · 1029 | refuted / refuted · 1074 |
| BestWindow3 | budget expired / budget expired · 12123 | refuted / refuted · 1895 | refuted / refuted · 2414 |
| DropLast | proved / proved · 1085 | refuted / refuted · 1031 | refuted / refuted · 921 |
| DropSecond | proved / proved · 974 | refuted / refuted · 982 | refuted / refuted · 848 |
| SwapEnds | proved / proved · 945 | refuted / refuted · 804 | refuted / refuted · 795 |
| ReverseThree | skipped / skipped · 634 | skipped / skipped · 653 | skipped / skipped · 643 |
| OddPositions | skipped / skipped · 662 | skipped / skipped · 671 | skipped / skipped · 632 |
| SecondToEnd | proved / proved · 1025 | refuted / refuted · 985 | refuted / refuted · 815 |
| Penultimate | proved / proved · 1019 | refuted / refuted · 922 | refuted / refuted · 848 |
| ThirdFromStart | proved / proved · 1034 | refuted / refuted · 931 | refuted / refuted · 1128 |
| AllAtLeast | skipped / skipped · 1170 | skipped / skipped · 1167 | skipped / skipped · 1063 |
| LargestKey | skipped / skipped · 792 | skipped / skipped · 804 | skipped / skipped · 864 |
| FullBranches | skipped / skipped · 833 | skipped / skipped · 689 | skipped / skipped · 891 |
| LeafCount | skipped / skipped · 671 | skipped / skipped · 652 | skipped / skipped · 641 |
| FoldOuter | proved / proved · 821 | refuted / refuted · 1016 | refuted / refuted · 1032 |
| PromoteRight | skipped / skipped · 875 | skipped / skipped · 878 | skipped / skipped · 715 |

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
| UniqueValues | Release | skipped: the 12000 ms --budget ended before this check finished |
| SharesValue | Release | skipped: the 12000 ms --budget ended before this check finished |
| BestWindow3 | Release | skipped: the 12000 ms --budget ended before this check finished |
| ReverseThree | Release, FaultA, FaultB | skipped: unsupported link operation in Algorithms::ReverseThree at IL_0004 |
| OddPositions | Release, FaultA, FaultB | skipped: expected a node snapshot, one transformation and a comparison in a standalone spec |
| AllAtLeast | Release, FaultA, FaultB | skipped: node markers require a standalone spec starting with Acyclic or IsTree. Unrecognized Prove::IsTree at Proof::CheckAllAtLeast IL_0018. The compiled method starts with newobj before the marker. Check for a captured lambda. |
| LargestKey | Release, FaultA, FaultB | skipped: expected a node snapshot, one transformation and a comparison in a standalone spec |
| FullBranches | Release, FaultA, FaultB | skipped: expected a node snapshot, one transformation and a comparison in a standalone spec |
| LeafCount | Release, FaultA, FaultB | skipped: expected a node snapshot, one transformation and a comparison in a standalone spec |
| PromoteRight | Release, FaultA, FaultB | skipped: expected a node snapshot, one transformation and a comparison in a standalone spec |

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
