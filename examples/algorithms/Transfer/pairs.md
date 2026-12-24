# Transfer benchmark

A complete case requires the original proof and both mutation refutations at both widths.

| Group | Originals proved | Mutations refuted | Complete cases | Process time (s) |
| --- | ---: | ---: | ---: | ---: |
| Arithmetic | 10/10 | 20/20 | 10/10 | 20.027 |
| Arrays | 10/10 | 18/20 | 8/10 | 52.331 |
| Collections | 8/8 | 16/16 | 8/8 | 15.640 |
| Nested loops | 7/8 | 16/16 | 7/8 | 42.391 |
| Lists | 8/8 | 16/16 | 8/8 | 19.158 |
| Trees | 6/6 | 12/12 | 6/6 | 13.630 |
| Total | 49/50 | 98/100 | 47/50 | 163.177 |

Unexpected proofs or refutations at either width occurred in 0 builds.

## Outcomes by build

| Outcome | Original | Fault A | Fault B |
| --- | ---: | ---: | ---: |
| budget expired | 1 | 0 | 0 |
| proved | 49 | 0 | 0 |
| refuted | 0 | 50 | 48 |
| skipped | 0 | 0 | 2 |

A split means the widths disagree. Each width counts separately below.

| Outcome | 32-bit | 64-bit |
| --- | ---: | ---: |
| budget expired | 1 | 1 |
| proved | 49 | 49 |
| refuted | 98 | 98 |
| skipped | 2 | 2 |

## Measurements

Prover SHA-256 was `06780564bf6d5aeebfed9ef8c83d9842048965e109103d473ad30b72c352392e`.

SDK 11.0.100 on macOS-27.2-arm64-arm-64bit-Mach-O with Z3 version 5.5.0.

Each process had a 12 s proof budget for both widths and a 3 s timeout per solver query. The outer limit was 15 s.
Median wall time was 720.5 ms across 150 processes, including startup. The longest took 12121 ms. The sum of process times was 163.177 s. Two processes could run concurrently.

Each cell gives the 32-bit and 64-bit outcomes, followed by wall time in milliseconds. The two mutations are listed in order in [mutations.json](mutations.json).

| Case | Original | Fault A | Fault B |
| --- | --- | --- | --- |
| SignCompare | proved / proved · 614 | refuted / refuted · 616 | refuted / refuted · 618 |
| SaturatingDifference | proved / proved · 627 | refuted / refuted · 568 | refuted / refuted · 579 |
| LatticePoints | proved / proved · 627 | refuted / refuted · 624 | refuted / refuted · 628 |
| NormalizeHour | proved / proved · 1439 | refuted / refuted · 1550 | refuted / refuted · 665 |
| RoundedQuarter | proved / proved · 640 | refuted / refuted · 637 | refuted / refuted · 642 |
| LowestBit | proved / proved · 569 | refuted / refuted · 589 | refuted / refuted · 594 |
| SameSign | proved / proved · 540 | refuted / refuted · 572 | refuted / refuted · 574 |
| ByteOrder | proved / proved · 585 | refuted / refuted · 583 | refuted / refuted · 559 |
| IsLeap | proved / proved · 586 | refuted / refuted · 585 | refuted / refuted · 697 |
| SecondOfFour | proved / proved · 654 | refuted / refuted · 610 | refuted / refuted · 656 |
| FirstNegative | proved / proved · 700 | refuted / refuted · 809 | skipped / skipped · 719 |
| LastDifferent | proved / proved · 676 | refuted / refuted · 891 | refuted / refuted · 896 |
| StrictRise | proved / proved · 1587 | refuted / refuted · 1491 | refuted / refuted · 586 |
| InitialZeros | proved / proved · 671 | refuted / refuted · 779 | skipped / skipped · 706 |
| AnyHighByte | proved / proved · 827 | refuted / refuted · 770 | refuted / refuted · 746 |
| FirstTurnDown | proved / proved · 2243 | refuted / refuted · 4661 | refuted / refuted · 5346 |
| CommonEnd | proved / proved · 1814 | refuted / refuted · 1162 | refuted / refuted · 799 |
| AlternatingSigns | proved / proved · 1578 | refuted / refuted · 1791 | refuted / refuted · 1359 |
| MissingSlot | proved / proved · 2149 | refuted / refuted · 6949 | refuted / refuted · 4522 |
| DisjointNeighbors | proved / proved · 1888 | refuted / refuted · 1815 | refuted / refuted · 1401 |
| TogglePair | proved / proved · 623 | refuted / refuted · 630 | refuted / refuted · 599 |
| FreshCount | proved / proved · 626 | refuted / refuted · 651 | refuted / refuted · 701 |
| Relabel | proved / proved · 686 | refuted / refuted · 675 | refuted / refuted · 689 |
| PutIfLarger | proved / proved · 660 | refuted / refuted · 615 | refuted / refuted · 631 |
| PopOr | proved / proved · 667 | refuted / refuted · 667 | refuted / refuted · 628 |
| SwapValues | proved / proved · 644 | refuted / refuted · 645 | refuted / refuted · 637 |
| TailOr | proved / proved · 635 | refuted / refuted · 660 | refuted / refuted · 673 |
| DropIfLast | proved / proved · 682 | refuted / refuted · 664 | refuted / refuted · 652 |
| UniqueValues | proved / proved · 1392 | refuted / refuted · 665 | refuted / refuted · 755 |
| SharesValue | proved / proved · 2535 | refuted / refuted · 2812 | refuted / refuted · 2295 |
| Symmetric3 | proved / proved · 829 | refuted / refuted · 851 | refuted / refuted · 808 |
| Trace3 | proved / proved · 748 | refuted / refuted · 738 | refuted / refuted · 742 |
| HasZeroRow | proved / proved · 1215 | refuted / refuted · 1145 | refuted / refuted · 896 |
| CountInversions4 | proved / proved · 999 | refuted / refuted · 1003 | refuted / refuted · 1031 |
| BinaryIdentity3 | proved / proved · 1464 | refuted / refuted · 1339 | refuted / refuted · 2952 |
| BestWindow3 | budget expired / budget expired · 12121 | refuted / refuted · 1969 | refuted / refuted · 1087 |
| DropLast | proved / proved · 965 | refuted / refuted · 1097 | refuted / refuted · 901 |
| DropSecond | proved / proved · 723 | refuted / refuted · 684 | refuted / refuted · 1208 |
| SwapEnds | proved / proved · 813 | refuted / refuted · 1198 | refuted / refuted · 649 |
| ReverseThree | proved / proved · 736 | refuted / refuted · 722 | refuted / refuted · 845 |
| OddPositions | proved / proved · 698 | refuted / refuted · 825 | refuted / refuted · 732 |
| SecondToEnd | proved / proved · 794 | refuted / refuted · 709 | refuted / refuted · 623 |
| Penultimate | proved / proved · 792 | refuted / refuted · 738 | refuted / refuted · 654 |
| ThirdFromStart | proved / proved · 644 | refuted / refuted · 795 | refuted / refuted · 613 |
| AllAtLeast | proved / proved · 775 | refuted / refuted · 700 | refuted / refuted · 594 |
| LargestKey | proved / proved · 774 | refuted / refuted · 696 | refuted / refuted · 969 |
| FullBranches | proved / proved · 791 | refuted / refuted · 814 | refuted / refuted · 844 |
| LeafCount | proved / proved · 850 | refuted / refuted · 880 | refuted / refuted · 969 |
| FoldOuter | proved / proved · 696 | refuted / refuted · 718 | refuted / refuted · 731 |
| PromoteRight | proved / proved · 579 | refuted / refuted · 671 | refuted / refuted · 579 |

## Open or unexpected checks

Matching messages are grouped. The raw JSON retains each width and solver profile.

| Case | Builds | Reason |
| --- | --- | --- |
| FirstNegative | FaultB | skipped: loop measure does not decrease at Algorithms::FirstNegative IL_0002 |
| InitialZeros | FaultB | skipped: loop measure does not decrease at Algorithms::InitialZeros IL_0002 |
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
