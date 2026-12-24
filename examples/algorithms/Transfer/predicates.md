# Transfer benchmark

A complete case requires the original proof and both mutation refutations at both widths.

| Group | Originals proved | Mutations refuted | Complete cases | Process time (s) |
| --- | ---: | ---: | ---: | ---: |
| Arithmetic | 10/10 | 20/20 | 10/10 | 22.284 |
| Arrays | 10/10 | 18/20 | 8/10 | 57.611 |
| Collections | 8/8 | 16/16 | 8/8 | 14.482 |
| Nested loops | 5/8 | 16/16 | 5/8 | 48.733 |
| Lists | 8/8 | 16/16 | 8/8 | 13.052 |
| Trees | 6/6 | 12/12 | 6/6 | 9.452 |
| Total | 47/50 | 98/100 | 45/50 | 165.614 |

Unexpected proofs or refutations at either width occurred in 0 builds.

## Outcomes by build

| Outcome | Original | Fault A | Fault B |
| --- | ---: | ---: | ---: |
| budget expired | 1 | 0 | 0 |
| proved | 47 | 0 | 0 |
| refuted | 0 | 50 | 48 |
| skipped | 0 | 0 | 2 |
| unknown | 2 | 0 | 0 |

A split means the widths disagree. Each width counts separately below.

| Outcome | 32-bit | 64-bit |
| --- | ---: | ---: |
| budget expired | 1 | 1 |
| proved | 47 | 47 |
| refuted | 98 | 98 |
| skipped | 2 | 2 |
| unknown | 2 | 2 |

## Measurements

Prover SHA-256 was `01471379061a4a3b562fe84813cd3c9446aeda89eee9f418f20343fb07897bd1`.

SDK 11.0.100 on macOS-27.2-arm64-arm-64bit-Mach-O with Z3 version 5.5.0.

Each process had a 12 s proof budget for both widths and a 3 s timeout per solver query. The outer limit was 15 s.
Median wall time was 630.5 ms across 150 processes, including startup. The longest took 12093 ms. The sum of process times was 165.614 s. Two processes could run concurrently.

Each cell gives the 32-bit and 64-bit outcomes, followed by wall time in milliseconds. The two mutations are listed in order in [mutations.json](mutations.json).

| Case | Original | Fault A | Fault B |
| --- | --- | --- | --- |
| SignCompare | proved / proved · 606 | refuted / refuted · 635 | refuted / refuted · 578 |
| SaturatingDifference | proved / proved · 593 | refuted / refuted · 677 | refuted / refuted · 655 |
| LatticePoints | proved / proved · 725 | refuted / refuted · 670 | refuted / refuted · 655 |
| NormalizeHour | proved / proved · 1606 | refuted / refuted · 1829 | refuted / refuted · 848 |
| RoundedQuarter | proved / proved · 766 | refuted / refuted · 714 | refuted / refuted · 745 |
| LowestBit | proved / proved · 628 | refuted / refuted · 673 | refuted / refuted · 641 |
| SameSign | proved / proved · 680 | refuted / refuted · 609 | refuted / refuted · 702 |
| ByteOrder | proved / proved · 587 | refuted / refuted · 666 | refuted / refuted · 655 |
| IsLeap | proved / proved · 611 | refuted / refuted · 650 | refuted / refuted · 768 |
| SecondOfFour | proved / proved · 680 | refuted / refuted · 672 | refuted / refuted · 760 |
| FirstNegative | proved / proved · 897 | refuted / refuted · 915 | skipped / skipped · 861 |
| LastDifferent | proved / proved · 807 | refuted / refuted · 1128 | refuted / refuted · 1117 |
| StrictRise | proved / proved · 2135 | refuted / refuted · 2148 | refuted / refuted · 795 |
| InitialZeros | proved / proved · 911 | refuted / refuted · 1150 | skipped / skipped · 1003 |
| AnyHighByte | proved / proved · 1030 | refuted / refuted · 1048 | refuted / refuted · 1039 |
| FirstTurnDown | proved / proved · 2755 | refuted / refuted · 5472 | refuted / refuted · 5700 |
| CommonEnd | proved / proved · 2020 | refuted / refuted · 1461 | refuted / refuted · 1014 |
| AlternatingSigns | proved / proved · 1724 | refuted / refuted · 1745 | refuted / refuted · 1289 |
| MissingSlot | proved / proved · 1913 | refuted / refuted · 6876 | refuted / refuted · 4193 |
| DisjointNeighbors | proved / proved · 1554 | refuted / refuted · 1626 | refuted / refuted · 1285 |
| TogglePair | proved / proved · 601 | refuted / refuted · 605 | refuted / refuted · 615 |
| FreshCount | proved / proved · 601 | refuted / refuted · 584 | refuted / refuted · 594 |
| Relabel | proved / proved · 558 | refuted / refuted · 576 | refuted / refuted · 631 |
| PutIfLarger | proved / proved · 633 | refuted / refuted · 607 | refuted / refuted · 620 |
| PopOr | proved / proved · 602 | refuted / refuted · 580 | refuted / refuted · 572 |
| SwapValues | proved / proved · 591 | refuted / refuted · 599 | refuted / refuted · 596 |
| TailOr | proved / proved · 637 | refuted / refuted · 646 | refuted / refuted · 613 |
| DropIfLast | proved / proved · 602 | refuted / refuted · 623 | refuted / refuted · 596 |
| UniqueValues | unknown / unknown · 10966 | refuted / refuted · 630 | refuted / refuted · 667 |
| SharesValue | unknown / unknown · 11440 | refuted / refuted · 1110 | refuted / refuted · 698 |
| Symmetric3 | proved / proved · 630 | refuted / refuted · 595 | refuted / refuted · 626 |
| Trace3 | proved / proved · 615 | refuted / refuted · 607 | refuted / refuted · 611 |
| HasZeroRow | proved / proved · 645 | refuted / refuted · 639 | refuted / refuted · 642 |
| CountInversions4 | proved / proved · 667 | refuted / refuted · 674 | refuted / refuted · 643 |
| BinaryIdentity3 | proved / proved · 690 | refuted / refuted · 664 | refuted / refuted · 672 |
| BestWindow3 | budget expired / budget expired · 12093 | refuted / refuted · 649 | refuted / refuted · 860 |
| DropLast | proved / proved · 550 | refuted / refuted · 520 | refuted / refuted · 509 |
| DropSecond | proved / proved · 555 | refuted / refuted · 795 | refuted / refuted · 605 |
| SwapEnds | proved / proved · 551 | refuted / refuted · 600 | refuted / refuted · 516 |
| ReverseThree | proved / proved · 510 | refuted / refuted · 514 | refuted / refuted · 519 |
| OddPositions | proved / proved · 532 | refuted / refuted · 523 | refuted / refuted · 529 |
| SecondToEnd | proved / proved · 542 | refuted / refuted · 524 | refuted / refuted · 516 |
| Penultimate | proved / proved · 548 | refuted / refuted · 526 | refuted / refuted · 516 |
| ThirdFromStart | proved / proved · 529 | refuted / refuted · 527 | refuted / refuted · 496 |
| AllAtLeast | proved / proved · 520 | refuted / refuted · 523 | refuted / refuted · 511 |
| LargestKey | proved / proved · 548 | refuted / refuted · 517 | refuted / refuted · 521 |
| FullBranches | proved / proved · 512 | refuted / refuted · 525 | refuted / refuted · 527 |
| LeafCount | proved / proved · 537 | refuted / refuted · 506 | refuted / refuted · 516 |
| FoldOuter | proved / proved · 479 | refuted / refuted · 502 | refuted / refuted · 522 |
| PromoteRight | proved / proved · 534 | refuted / refuted · 589 | refuted / refuted · 563 |

## Open or unexpected checks

Matching messages are grouped. The raw JSON retains each width and solver profile.

| Case | Builds | Reason |
| --- | --- | --- |
| FirstNegative | FaultB | skipped: loop measure does not decrease at Algorithms::FirstNegative IL_0002 |
| InitialZeros | FaultB | skipped: loop measure does not decrease at Algorithms::InitialZeros IL_0002 |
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
