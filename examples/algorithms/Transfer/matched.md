# Transfer benchmark

A complete case requires the original proof and both mutation refutations at both widths.

| Group | Originals proved | Mutations refuted | Complete cases | Process time (s) |
| --- | ---: | ---: | ---: | ---: |
| Arithmetic | 10/10 | 20/20 | 10/10 | 19.955 |
| Arrays | 5/10 | 8/20 | 2/10 | 597.181 |
| Collections | 7/8 | 14/16 | 7/8 | 22.259 |
| Nested loops | 5/8 | 11/16 | 5/8 | 258.810 |
| Lists | 6/8 | 12/16 | 6/8 | 17.557 |
| Trees | 1/6 | 2/12 | 1/6 | 11.279 |
| Total | 34/50 | 67/100 | 31/50 | 927.041 |

Unexpected proofs or refutations at either width occurred in 0 builds.

## Outcomes by build

| Outcome | Original | Fault A | Fault B |
| --- | ---: | ---: | ---: |
| budget expired | 5 | 6 | 6 |
| proved | 34 | 0 | 0 |
| refuted | 0 | 34 | 33 |
| skipped | 8 | 8 | 10 |
| split | 0 | 2 | 1 |
| unknown | 2 | 0 | 0 |
| unroll limit | 1 | 0 | 0 |

A split means the widths disagree. Each width counts separately below.

| Outcome | 32-bit | 64-bit |
| --- | ---: | ---: |
| budget expired | 17 | 17 |
| proved | 34 | 34 |
| refuted | 68 | 69 |
| skipped | 26 | 26 |
| unknown | 4 | 3 |
| unroll limit | 1 | 1 |

## Measurements

Prover SHA-256 was `5c103864b30615d37d84a81abfed9a4e1639dba155efb400500e5c24108223ae`.

SDK 11.0.100 on macOS-27.2-arm64-arm-64bit-Mach-O with Z3 version 5.5.0.

Each process had a 40 s proof budget for both widths and a 3 s timeout per solver query. The outer limit was 45 s.
Median wall time was 788 ms across 150 processes, including startup. The longest took 40209 ms. The sum of process times was 927.041 s. Two processes could run concurrently.

Each cell gives the 32-bit and 64-bit outcomes, followed by wall time in milliseconds. The two mutations are listed in order in [mutations.json](mutations.json).

| Case | Original | Fault A | Fault B |
| --- | --- | --- | --- |
| SignCompare | proved / proved · 588 | refuted / refuted · 608 | refuted / refuted · 592 |
| SaturatingDifference | proved / proved · 581 | refuted / refuted · 567 | refuted / refuted · 566 |
| LatticePoints | proved / proved · 639 | refuted / refuted · 624 | refuted / refuted · 599 |
| NormalizeHour | proved / proved · 1499 | refuted / refuted · 1621 | refuted / refuted · 668 |
| RoundedQuarter | proved / proved · 629 | refuted / refuted · 610 | refuted / refuted · 631 |
| LowestBit | proved / proved · 560 | refuted / refuted · 563 | refuted / refuted · 559 |
| SameSign | proved / proved · 573 | refuted / refuted · 559 | refuted / refuted · 588 |
| ByteOrder | proved / proved · 582 | refuted / refuted · 597 | refuted / refuted · 603 |
| IsLeap | proved / proved · 565 | refuted / refuted · 604 | refuted / refuted · 680 |
| SecondOfFour | proved / proved · 644 | refuted / refuted · 619 | refuted / refuted · 637 |
| FirstNegative | proved / proved · 700 | refuted / refuted · 788 | skipped / skipped · 729 |
| LastDifferent | proved / proved · 696 | refuted / refuted · 971 | refuted / refuted · 999 |
| StrictRise | proved / proved · 1601 | refuted / refuted · 1597 | budget expired / budget expired · 40120 |
| InitialZeros | proved / proved · 676 | refuted / refuted · 788 | skipped / skipped · 708 |
| AnyHighByte | proved / proved · 787 | refuted / refuted · 771 | refuted / refuted · 726 |
| FirstTurnDown | budget expired / budget expired · 40117 | budget expired / budget expired · 40124 | budget expired / budget expired · 40171 |
| CommonEnd | unroll limit / unroll limit · 21734 | budget expired / budget expired · 40169 | refuted / refuted · 778 |
| AlternatingSigns | budget expired / budget expired · 40167 | budget expired / budget expired · 40127 | budget expired / budget expired · 40135 |
| MissingSlot | budget expired / budget expired · 40134 | budget expired / budget expired · 40201 | budget expired / budget expired · 40209 |
| DisjointNeighbors | budget expired / budget expired · 40147 | budget expired / budget expired · 40147 | budget expired / budget expired · 40164 |
| TogglePair | proved / proved · 901 | refuted / refuted · 929 | refuted / refuted · 920 |
| FreshCount | proved / proved · 861 | refuted / refuted · 814 | refuted / refuted · 902 |
| Relabel | proved / proved · 833 | refuted / refuted · 836 | refuted / refuted · 821 |
| PutIfLarger | proved / proved · 827 | refuted / refuted · 923 | refuted / refuted · 970 |
| PopOr | proved / proved · 888 | refuted / refuted · 942 | refuted / refuted · 893 |
| SwapValues | proved / proved · 929 | refuted / refuted · 942 | refuted / refuted · 967 |
| TailOr | skipped / skipped · 886 | skipped / skipped · 866 | skipped / skipped · 862 |
| DropIfLast | proved / proved · 1126 | refuted / refuted · 1229 | refuted / refuted · 1192 |
| UniqueValues | unknown / unknown · 25339 | unknown / refuted · 20773 | unknown / refuted · 20543 |
| SharesValue | unknown / unknown · 22756 | refuted / unknown · 28548 | refuted / refuted · 2284 |
| Symmetric3 | proved / proved · 1336 | refuted / refuted · 1190 | refuted / refuted · 1242 |
| Trace3 | proved / proved · 1271 | refuted / refuted · 1138 | refuted / refuted · 1013 |
| HasZeroRow | proved / proved · 1384 | refuted / refuted · 1226 | refuted / refuted · 1193 |
| CountInversions4 | proved / proved · 1345 | refuted / refuted · 1199 | refuted / refuted · 1154 |
| BinaryIdentity3 | proved / proved · 1159 | refuted / refuted · 1147 | refuted / refuted · 1125 |
| BestWindow3 | budget expired / budget expired · 40164 | budget expired / budget expired · 40154 | budget expired / budget expired · 40127 |
| DropLast | proved / proved · 881 | refuted / refuted · 856 | refuted / refuted · 859 |
| DropSecond | proved / proved · 838 | refuted / refuted · 796 | refuted / refuted · 787 |
| SwapEnds | proved / proved · 784 | refuted / refuted · 779 | refuted / refuted · 752 |
| ReverseThree | skipped / skipped · 653 | skipped / skipped · 623 | skipped / skipped · 620 |
| OddPositions | skipped / skipped · 610 | skipped / skipped · 605 | skipped / skipped · 577 |
| SecondToEnd | proved / proved · 722 | refuted / refuted · 726 | refuted / refuted · 749 |
| Penultimate | proved / proved · 754 | refuted / refuted · 727 | refuted / refuted · 720 |
| ThirdFromStart | proved / proved · 739 | refuted / refuted · 721 | refuted / refuted · 679 |
| AllAtLeast | skipped / skipped · 678 | skipped / skipped · 657 | skipped / skipped · 658 |
| LargestKey | skipped / skipped · 561 | skipped / skipped · 561 | skipped / skipped · 584 |
| FullBranches | skipped / skipped · 595 | skipped / skipped · 591 | skipped / skipped · 589 |
| LeafCount | skipped / skipped · 620 | skipped / skipped · 615 | skipped / skipped · 593 |
| FoldOuter | proved / proved · 705 | refuted / refuted · 721 | refuted / refuted · 768 |
| PromoteRight | skipped / skipped · 603 | skipped / skipped · 596 | skipped / skipped · 584 |

## Open or unexpected checks

Matching messages are grouped. The raw JSON retains each width and solver profile.

| Case | Builds | Reason |
| --- | --- | --- |
| FirstNegative | FaultB | skipped: loop measure does not decrease at Algorithms::FirstNegative IL_0002 |
| StrictRise | FaultB | skipped: the 40000 ms --budget ended before this check finished |
| InitialZeros | FaultB | skipped: loop measure does not decrease at Algorithms::InitialZeros IL_0002 |
| FirstTurnDown | Release, FaultA, FaultB | skipped: the 40000 ms --budget ended before this check finished |
| CommonEnd | Release | a loop still runs after 160 rounds at Algorithms::CommonEnd IL_0008 |
| CommonEnd | FaultA | skipped: the 40000 ms --budget ended before this check finished |
| AlternatingSigns | Release, FaultA, FaultB | skipped: the 40000 ms --budget ended before this check finished |
| MissingSlot | Release, FaultA, FaultB | skipped: the 40000 ms --budget ended before this check finished |
| DisjointNeighbors | Release, FaultA, FaultB | skipped: the 40000 ms --budget ended before this check finished |
| TailOr | Release, FaultA, FaultB | skipped: a Contract.ForAll whose lambda writes memory |
| UniqueValues | Release | returns false at Proof::CheckUniqueValues: z3 says unknown a loop still runs after 160 rounds at Algorithms::UniqueValues IL_0016: z3 says unknown / returns false at Proof::CheckUniqueValues: z3 says unknown |
| UniqueValues | FaultA | returns false at Proof::CheckUniqueValues: z3 says unknown |
| UniqueValues | FaultB | a loop still runs after 160 rounds at Algorithms::UniqueValues IL_0016: z3 says unknown |
| SharesValue | Release | returns false at Proof::CheckSharesValue: z3 says unknown |
| SharesValue | FaultA | a loop still runs after 160 rounds at Algorithms::SharesValue IL_0024: z3 says unknown |
| BestWindow3 | Release, FaultA, FaultB | skipped: the 40000 ms --budget ended before this check finished |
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
