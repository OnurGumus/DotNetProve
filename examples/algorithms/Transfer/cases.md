# Transfer benchmark

A complete case requires the original proof and both mutation refutations at both widths.

| Group | Originals proved | Mutations refuted | Complete cases | Process time (s) |
| --- | ---: | ---: | ---: | ---: |
| Arithmetic | 10/10 | 20/20 | 10/10 | 22.533 |
| Arrays | 5/10 | 8/20 | 2/10 | 196.531 |
| Collections | 7/8 | 14/16 | 7/8 | 14.906 |
| Nested loops | 5/8 | 12/16 | 5/8 | 99.285 |
| Lists | 6/8 | 12/16 | 6/8 | 12.442 |
| Trees | 1/6 | 2/12 | 1/6 | 8.383 |
| Total | 34/50 | 68/100 | 31/50 | 354.080 |

Unexpected proofs or refutations at either width occurred in 0 builds.

## Outcomes by build

| Outcome | Original | Fault A | Fault B |
| --- | ---: | ---: | ---: |
| budget expired | 6 | 6 | 6 |
| proved | 34 | 0 | 0 |
| refuted | 0 | 35 | 33 |
| skipped | 8 | 8 | 10 |
| split | 0 | 1 | 1 |
| unknown | 2 | 0 | 0 |

A split means the widths disagree. Each width counts separately below.

| Outcome | 32-bit | 64-bit |
| --- | ---: | ---: |
| budget expired | 18 | 19 |
| proved | 34 | 34 |
| refuted | 69 | 69 |
| skipped | 26 | 26 |
| unknown | 3 | 2 |

## Measurements

Prover SHA-256 was `5c103864b30615d37d84a81abfed9a4e1639dba155efb400500e5c24108223ae`.

SDK 11.0.100 on macOS-27.2-arm64-arm-64bit-Mach-O with Z3 version 5.5.0.

Each process had a 12 s proof budget for both widths and a 3 s timeout per solver query. The outer limit was 15 s.
Median wall time was 656 ms across 150 processes, including startup. The longest took 12164 ms. The sum of process times was 354.080 s. Two processes could run concurrently.

Each cell gives the 32-bit and 64-bit outcomes, followed by wall time in milliseconds. The two mutations are listed in order in [mutations.json](mutations.json).

| Case | Original | Fault A | Fault B |
| --- | --- | --- | --- |
| SignCompare | proved / proved · 657 | refuted / refuted · 657 | refuted / refuted · 682 |
| SaturatingDifference | proved / proved · 676 | refuted / refuted · 680 | refuted / refuted · 675 |
| LatticePoints | proved / proved · 644 | refuted / refuted · 644 | refuted / refuted · 691 |
| NormalizeHour | proved / proved · 1641 | refuted / refuted · 1761 | refuted / refuted · 798 |
| RoundedQuarter | proved / proved · 754 | refuted / refuted · 765 | refuted / refuted · 695 |
| LowestBit | proved / proved · 602 | refuted / refuted · 665 | refuted / refuted · 622 |
| SameSign | proved / proved · 628 | refuted / refuted · 612 | refuted / refuted · 688 |
| ByteOrder | proved / proved · 676 | refuted / refuted · 707 | refuted / refuted · 679 |
| IsLeap | proved / proved · 673 | refuted / refuted · 656 | refuted / refuted · 745 |
| SecondOfFour | proved / proved · 692 | refuted / refuted · 738 | refuted / refuted · 730 |
| FirstNegative | proved / proved · 806 | refuted / refuted · 911 | skipped / skipped · 801 |
| LastDifferent | proved / proved · 785 | refuted / refuted · 1070 | refuted / refuted · 1119 |
| StrictRise | proved / proved · 1830 | refuted / refuted · 1835 | budget expired / budget expired · 12164 |
| InitialZeros | proved / proved · 753 | refuted / refuted · 959 | skipped / skipped · 781 |
| AnyHighByte | proved / proved · 917 | refuted / refuted · 813 | refuted / refuted · 825 |
| FirstTurnDown | budget expired / budget expired · 12095 | budget expired / budget expired · 12103 | budget expired / budget expired · 12109 |
| CommonEnd | budget expired / budget expired · 12114 | budget expired / budget expired · 12117 | refuted / refuted · 675 |
| AlternatingSigns | budget expired / budget expired · 12103 | budget expired / budget expired · 12100 | budget expired / budget expired · 12107 |
| MissingSlot | budget expired / budget expired · 12110 | budget expired / budget expired · 12107 | budget expired / budget expired · 12106 |
| DisjointNeighbors | budget expired / budget expired · 12104 | budget expired / budget expired · 12103 | budget expired / budget expired · 12109 |
| TogglePair | proved / proved · 620 | refuted / refuted · 599 | refuted / refuted · 631 |
| FreshCount | proved / proved · 680 | refuted / refuted · 631 | refuted / refuted · 618 |
| Relabel | proved / proved · 656 | refuted / refuted · 645 | refuted / refuted · 699 |
| PutIfLarger | proved / proved · 616 | refuted / refuted · 620 | refuted / refuted · 659 |
| PopOr | proved / proved · 620 | refuted / refuted · 607 | refuted / refuted · 593 |
| SwapValues | proved / proved · 633 | refuted / refuted · 639 | refuted / refuted · 631 |
| TailOr | skipped / skipped · 523 | skipped / skipped · 518 | skipped / skipped · 515 |
| DropIfLast | proved / proved · 624 | refuted / refuted · 663 | refuted / refuted · 666 |
| UniqueValues | unknown / unknown · 11092 | refuted / refuted · 6119 | unknown / refuted · 11610 |
| SharesValue | unknown / unknown · 11304 | refuted / budget expired · 12056 | refuted / refuted · 700 |
| Symmetric3 | proved / proved · 649 | refuted / refuted · 645 | refuted / refuted · 637 |
| Trace3 | proved / proved · 640 | refuted / refuted · 668 | refuted / refuted · 678 |
| HasZeroRow | proved / proved · 767 | refuted / refuted · 655 | refuted / refuted · 654 |
| CountInversions4 | proved / proved · 653 | refuted / refuted · 723 | refuted / refuted · 662 |
| BinaryIdentity3 | proved / proved · 722 | refuted / refuted · 695 | refuted / refuted · 644 |
| BestWindow3 | budget expired / budget expired · 12106 | budget expired / budget expired · 12101 | budget expired / budget expired · 12105 |
| DropLast | proved / proved · 563 | refuted / refuted · 512 | refuted / refuted · 534 |
| DropSecond | proved / proved · 552 | refuted / refuted · 549 | refuted / refuted · 532 |
| SwapEnds | proved / proved · 544 | refuted / refuted · 551 | refuted / refuted · 544 |
| ReverseThree | skipped / skipped · 453 | skipped / skipped · 446 | skipped / skipped · 434 |
| OddPositions | skipped / skipped · 454 | skipped / skipped · 453 | skipped / skipped · 473 |
| SecondToEnd | proved / proved · 539 | refuted / refuted · 552 | refuted / refuted · 514 |
| Penultimate | proved / proved · 530 | refuted / refuted · 548 | refuted / refuted · 566 |
| ThirdFromStart | proved / proved · 525 | refuted / refuted · 534 | refuted / refuted · 540 |
| AllAtLeast | skipped / skipped · 498 | skipped / skipped · 489 | skipped / skipped · 488 |
| LargestKey | skipped / skipped · 419 | skipped / skipped · 419 | skipped / skipped · 410 |
| FullBranches | skipped / skipped · 414 | skipped / skipped · 410 | skipped / skipped · 427 |
| LeafCount | skipped / skipped · 427 | skipped / skipped · 426 | skipped / skipped · 417 |
| FoldOuter | proved / proved · 589 | refuted / refuted · 631 | refuted / refuted · 576 |
| PromoteRight | skipped / skipped · 445 | skipped / skipped · 451 | skipped / skipped · 447 |

## Open or unexpected checks

Matching messages are grouped. The raw JSON retains each width and solver profile.

| Case | Builds | Reason |
| --- | --- | --- |
| FirstNegative | FaultB | skipped: loop measure does not decrease at Algorithms::FirstNegative IL_0002 |
| StrictRise | FaultB | skipped: the 12000 ms --budget ended before this check finished |
| InitialZeros | FaultB | skipped: loop measure does not decrease at Algorithms::InitialZeros IL_0002 |
| FirstTurnDown | Release, FaultA, FaultB | skipped: the 12000 ms --budget ended before this check finished |
| CommonEnd | Release, FaultA | skipped: the 12000 ms --budget ended before this check finished |
| AlternatingSigns | Release, FaultA, FaultB | skipped: the 12000 ms --budget ended before this check finished |
| MissingSlot | Release, FaultA, FaultB | skipped: the 12000 ms --budget ended before this check finished |
| DisjointNeighbors | Release, FaultA, FaultB | skipped: the 12000 ms --budget ended before this check finished |
| TailOr | Release, FaultA, FaultB | skipped: a Contract.ForAll whose lambda writes memory |
| UniqueValues | Release | returns false at Proof::CheckUniqueValues: z3 says unknown |
| UniqueValues | FaultB | a loop still runs after 160 rounds at Algorithms::UniqueValues IL_0016: z3 says unknown / returns false at Proof::CheckUniqueValues: z3 says unknown |
| SharesValue | Release | returns false at Proof::CheckSharesValue: z3 says unknown |
| SharesValue | FaultA | skipped: the 12000 ms --budget ended before this check finished |
| BestWindow3 | Release, FaultA, FaultB | skipped: the 12000 ms --budget ended before this check finished |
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
