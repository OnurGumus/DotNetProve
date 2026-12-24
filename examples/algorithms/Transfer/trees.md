# Transfer benchmark

A complete case requires the original proof and both mutation refutations at both widths.

| Group | Originals proved | Mutations refuted | Complete cases | Process time (s) |
| --- | ---: | ---: | ---: | ---: |
| Arithmetic | 10/10 | 20/20 | 10/10 | 22.064 |
| Arrays | 7/10 | 18/20 | 5/10 | 71.302 |
| Collections | 7/8 | 14/16 | 7/8 | 18.887 |
| Nested loops | 5/8 | 16/16 | 5/8 | 53.086 |
| Lists | 6/8 | 12/16 | 6/8 | 13.867 |
| Trees | 5/6 | 10/12 | 5/6 | 9.672 |
| Total | 40/50 | 90/100 | 38/50 | 188.878 |

Unexpected proofs or refutations at either width occurred in 0 builds.

## Outcomes by build

| Outcome | Original | Fault A | Fault B |
| --- | ---: | ---: | ---: |
| budget expired | 5 | 0 | 0 |
| proved | 40 | 0 | 0 |
| refuted | 0 | 46 | 44 |
| skipped | 4 | 4 | 6 |
| split | 1 | 0 | 0 |

A split means the widths disagree. Each width counts separately below.

| Outcome | 32-bit | 64-bit |
| --- | ---: | ---: |
| budget expired | 5 | 6 |
| proved | 40 | 40 |
| refuted | 90 | 90 |
| skipped | 14 | 14 |
| unknown | 1 | 0 |

## Measurements

Prover SHA-256 was `e3ab026721b93b9a515ed07f3d792dcc33e84d444f34bc69b34f0f9bd7b5803d`.

SDK 11.0.100 on macOS-27.2-arm64-arm-64bit-Mach-O with Z3 version 5.5.0.

Each process had a 12 s proof budget for both widths and a 3 s timeout per solver query. The outer limit was 15 s.
Median wall time was 730 ms across 150 processes, including startup. The longest took 12117 ms. The sum of process times was 188.878 s. Two processes could run concurrently.

Each cell gives the 32-bit and 64-bit outcomes, followed by wall time in milliseconds. The two mutations are listed in order in [mutations.json](mutations.json).

| Case | Original | Fault A | Fault B |
| --- | --- | --- | --- |
| SignCompare | proved / proved · 635 | refuted / refuted · 642 | refuted / refuted · 603 |
| SaturatingDifference | proved / proved · 598 | refuted / refuted · 637 | refuted / refuted · 658 |
| LatticePoints | proved / proved · 647 | refuted / refuted · 652 | refuted / refuted · 601 |
| NormalizeHour | proved / proved · 1518 | refuted / refuted · 1692 | refuted / refuted · 753 |
| RoundedQuarter | proved / proved · 711 | refuted / refuted · 709 | refuted / refuted · 750 |
| LowestBit | proved / proved · 708 | refuted / refuted · 641 | refuted / refuted · 629 |
| SameSign | proved / proved · 670 | refuted / refuted · 675 | refuted / refuted · 644 |
| ByteOrder | proved / proved · 648 | refuted / refuted · 658 | refuted / refuted · 663 |
| IsLeap | proved / proved · 663 | refuted / refuted · 671 | refuted / refuted · 798 |
| SecondOfFour | proved / proved · 763 | refuted / refuted · 700 | refuted / refuted · 727 |
| FirstNegative | proved / proved · 779 | refuted / refuted · 930 | skipped / skipped · 870 |
| LastDifferent | proved / proved · 825 | refuted / refuted · 1155 | refuted / refuted · 1169 |
| StrictRise | proved / proved · 2052 | refuted / refuted · 2022 | refuted / refuted · 741 |
| InitialZeros | proved / proved · 818 | refuted / refuted · 952 | skipped / skipped · 872 |
| AnyHighByte | proved / proved · 950 | refuted / refuted · 919 | refuted / refuted · 972 |
| FirstTurnDown | budget expired / budget expired · 12117 | refuted / refuted · 831 | refuted / refuted · 794 |
| CommonEnd | budget expired / budget expired · 12116 | refuted / refuted · 1234 | refuted / refuted · 908 |
| AlternatingSigns | proved / proved · 1927 | refuted / refuted · 2110 | refuted / refuted · 1763 |
| MissingSlot | budget expired / budget expired · 12114 | refuted / refuted · 1471 | refuted / refuted · 1395 |
| DisjointNeighbors | proved / proved · 2292 | refuted / refuted · 2281 | refuted / refuted · 1923 |
| TogglePair | proved / proved · 787 | refuted / refuted · 801 | refuted / refuted · 731 |
| FreshCount | proved / proved · 729 | refuted / refuted · 746 | refuted / refuted · 813 |
| Relabel | proved / proved · 769 | refuted / refuted · 767 | refuted / refuted · 770 |
| PutIfLarger | proved / proved · 753 | refuted / refuted · 779 | refuted / refuted · 777 |
| PopOr | proved / proved · 769 | refuted / refuted · 799 | refuted / refuted · 750 |
| SwapValues | proved / proved · 804 | refuted / refuted · 792 | refuted / refuted · 862 |
| TailOr | skipped / skipped · 656 | skipped / skipped · 668 | skipped / skipped · 758 |
| DropIfLast | proved / proved · 981 | refuted / refuted · 972 | refuted / refuted · 854 |
| UniqueValues | unknown / budget expired · 12077 | refuted / refuted · 965 | refuted / refuted · 1074 |
| SharesValue | budget expired / budget expired · 12114 | refuted / refuted · 920 | refuted / refuted · 868 |
| Symmetric3 | proved / proved · 763 | refuted / refuted · 676 | refuted / refuted · 710 |
| Trace3 | proved / proved · 665 | refuted / refuted · 659 | refuted / refuted · 677 |
| HasZeroRow | proved / proved · 724 | refuted / refuted · 745 | refuted / refuted · 709 |
| CountInversions4 | proved / proved · 809 | refuted / refuted · 798 | refuted / refuted · 758 |
| BinaryIdentity3 | proved / proved · 813 | refuted / refuted · 809 | refuted / refuted · 776 |
| BestWindow3 | budget expired / budget expired · 12110 | refuted / refuted · 754 | refuted / refuted · 1113 |
| DropLast | proved / proved · 718 | refuted / refuted · 628 | refuted / refuted · 742 |
| DropSecond | proved / proved · 725 | refuted / refuted · 679 | refuted / refuted · 711 |
| SwapEnds | proved / proved · 655 | refuted / refuted · 596 | refuted / refuted · 576 |
| ReverseThree | skipped / skipped · 522 | skipped / skipped · 531 | skipped / skipped · 504 |
| OddPositions | skipped / skipped · 469 | skipped / skipped · 479 | skipped / skipped · 476 |
| SecondToEnd | proved / proved · 584 | refuted / refuted · 546 | refuted / refuted · 553 |
| Penultimate | proved / proved · 544 | refuted / refuted · 522 | refuted / refuted · 515 |
| ThirdFromStart | proved / proved · 521 | refuted / refuted · 529 | refuted / refuted · 542 |
| AllAtLeast | proved / proved · 538 | refuted / refuted · 528 | refuted / refuted · 541 |
| LargestKey | proved / proved · 556 | refuted / refuted · 541 | refuted / refuted · 524 |
| FullBranches | proved / proved · 563 | refuted / refuted · 576 | refuted / refuted · 573 |
| LeafCount | proved / proved · 570 | refuted / refuted · 572 | refuted / refuted · 607 |
| FoldOuter | proved / proved · 571 | refuted / refuted · 547 | refuted / refuted · 552 |
| PromoteRight | skipped / skipped · 433 | skipped / skipped · 438 | skipped / skipped · 442 |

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
