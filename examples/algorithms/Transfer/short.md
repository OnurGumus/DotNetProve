# Transfer benchmark

A complete case requires the original proof and both mutation refutations at both widths.

| Group | Originals proved | Mutations refuted | Complete cases | Process time (s) |
| --- | ---: | ---: | ---: | ---: |
| Arithmetic | 10/10 | 20/20 | 10/10 | 37.500 |
| Arrays | 5/10 | 18/20 | 3/10 | 101.981 |
| Collections | 7/8 | 14/16 | 7/8 | 35.762 |
| Nested loops | 5/8 | 16/16 | 5/8 | 70.866 |
| Lists | 6/8 | 12/16 | 6/8 | 40.506 |
| Trees | 1/6 | 2/12 | 1/6 | 24.967 |
| Total | 34/50 | 82/100 | 32/50 | 311.582 |

Unexpected proofs or refutations at either width occurred in 0 builds.

## Outcomes by build

| Outcome | Original | Fault A | Fault B |
| --- | ---: | ---: | ---: |
| budget expired | 8 | 0 | 0 |
| proved | 34 | 0 | 0 |
| refuted | 0 | 42 | 40 |
| skipped | 8 | 8 | 10 |

A split means the widths disagree. Each width counts separately below.

| Outcome | 32-bit | 64-bit |
| --- | ---: | ---: |
| budget expired | 8 | 8 |
| proved | 34 | 34 |
| refuted | 82 | 82 |
| skipped | 26 | 26 |

## Measurements

Prover SHA-256 was `35315d97c8a2c372814f7d40cc8c4b57b2775503af883dc2a75c5c12bd8835e4`.

SDK 11.0.100 on macOS-27.2-arm64-arm-64bit-Mach-O with Z3 version 5.5.0.

Each process had a 12 s proof budget for both widths and a 3 s timeout per solver query. The outer limit was 15 s.
Median wall time was 1418.5 ms across 150 processes, including startup. The longest took 12236 ms. The sum of process times was 311.582 s. Two processes could run concurrently.

Each cell gives the 32-bit and 64-bit outcomes, followed by wall time in milliseconds. The two mutations are listed in order in [mutations.json](mutations.json).

| Case | Original | Fault A | Fault B |
| --- | --- | --- | --- |
| SignCompare | proved / proved · 1232 | refuted / refuted · 1239 | refuted / refuted · 1249 |
| SaturatingDifference | proved / proved · 1311 | refuted / refuted · 951 | refuted / refuted · 1006 |
| LatticePoints | proved / proved · 1143 | refuted / refuted · 1083 | refuted / refuted · 977 |
| NormalizeHour | proved / proved · 3336 | refuted / refuted · 3531 | refuted / refuted · 1215 |
| RoundedQuarter | proved / proved · 1045 | refuted / refuted · 943 | refuted / refuted · 1027 |
| LowestBit | proved / proved · 921 | refuted / refuted · 1082 | refuted / refuted · 1106 |
| SameSign | proved / proved · 1382 | refuted / refuted · 1355 | refuted / refuted · 1050 |
| ByteOrder | proved / proved · 1075 | refuted / refuted · 986 | refuted / refuted · 940 |
| IsLeap | proved / proved · 1005 | refuted / refuted · 958 | refuted / refuted · 1109 |
| SecondOfFour | proved / proved · 1113 | refuted / refuted · 1085 | refuted / refuted · 1045 |
| FirstNegative | proved / proved · 1277 | refuted / refuted · 1589 | skipped / skipped · 1296 |
| LastDifferent | proved / proved · 1189 | refuted / refuted · 1902 | refuted / refuted · 2035 |
| StrictRise | proved / proved · 2668 | refuted / refuted · 2808 | refuted / refuted · 1138 |
| InitialZeros | proved / proved · 1288 | refuted / refuted · 1620 | skipped / skipped · 1470 |
| AnyHighByte | proved / proved · 1237 | refuted / refuted · 1685 | refuted / refuted · 1496 |
| FirstTurnDown | budget expired / budget expired · 12148 | refuted / refuted · 1494 | refuted / refuted · 1341 |
| CommonEnd | budget expired / budget expired · 12177 | refuted / refuted · 1785 | refuted / refuted · 1359 |
| AlternatingSigns | budget expired / budget expired · 12148 | refuted / refuted · 1145 | refuted / refuted · 1150 |
| MissingSlot | budget expired / budget expired · 12142 | refuted / refuted · 2494 | refuted / refuted · 2226 |
| DisjointNeighbors | budget expired / budget expired · 12139 | refuted / refuted · 1830 | refuted / refuted · 1705 |
| TogglePair | proved / proved · 1341 | refuted / refuted · 1001 | refuted / refuted · 1573 |
| FreshCount | proved / proved · 1415 | refuted / refuted · 1310 | refuted / refuted · 997 |
| Relabel | proved / proved · 1091 | refuted / refuted · 1060 | refuted / refuted · 1034 |
| PutIfLarger | proved / proved · 1488 | refuted / refuted · 1814 | refuted / refuted · 1339 |
| PopOr | proved / proved · 1605 | refuted / refuted · 1597 | refuted / refuted · 1199 |
| SwapValues | proved / proved · 1422 | refuted / refuted · 1891 | refuted / refuted · 1724 |
| TailOr | skipped / skipped · 1505 | skipped / skipped · 1097 | skipped / skipped · 1329 |
| DropIfLast | proved / proved · 1602 | refuted / refuted · 2453 | refuted / refuted · 2875 |
| UniqueValues | budget expired / budget expired · 12178 | refuted / refuted · 1520 | refuted / refuted · 1973 |
| SharesValue | budget expired / budget expired · 12190 | refuted / refuted · 1729 | refuted / refuted · 1813 |
| Symmetric3 | proved / proved · 1391 | refuted / refuted · 1162 | refuted / refuted · 1223 |
| Trace3 | proved / proved · 1279 | refuted / refuted · 1354 | refuted / refuted · 1901 |
| HasZeroRow | proved / proved · 2176 | refuted / refuted · 1540 | refuted / refuted · 1377 |
| CountInversions4 | proved / proved · 1719 | refuted / refuted · 1379 | refuted / refuted · 1455 |
| BinaryIdentity3 | proved / proved · 1575 | refuted / refuted · 1725 | refuted / refuted · 1383 |
| BestWindow3 | budget expired / budget expired · 12236 | refuted / refuted · 1773 | refuted / refuted · 2815 |
| DropLast | proved / proved · 1932 | refuted / refuted · 2208 | refuted / refuted · 1132 |
| DropSecond | proved / proved · 1912 | refuted / refuted · 2241 | refuted / refuted · 1633 |
| SwapEnds | proved / proved · 1659 | refuted / refuted · 1489 | refuted / refuted · 1403 |
| ReverseThree | skipped / skipped · 1009 | skipped / skipped · 1095 | skipped / skipped · 2071 |
| OddPositions | skipped / skipped · 2266 | skipped / skipped · 1303 | skipped / skipped · 1189 |
| SecondToEnd | proved / proved · 2123 | refuted / refuted · 2345 | refuted / refuted · 2058 |
| Penultimate | proved / proved · 1771 | refuted / refuted · 1544 | refuted / refuted · 1367 |
| ThirdFromStart | proved / proved · 855 | refuted / refuted · 2136 | refuted / refuted · 1765 |
| AllAtLeast | skipped / skipped · 1430 | skipped / skipped · 1606 | skipped / skipped · 1493 |
| LargestKey | skipped / skipped · 1409 | skipped / skipped · 1529 | skipped / skipped · 1203 |
| FullBranches | skipped / skipped · 1289 | skipped / skipped · 1494 | skipped / skipped · 1167 |
| LeafCount | skipped / skipped · 1536 | skipped / skipped · 1029 | skipped / skipped · 1181 |
| FoldOuter | proved / proved · 1666 | refuted / refuted · 2011 | refuted / refuted · 1727 |
| PromoteRight | skipped / skipped · 1079 | skipped / skipped · 1137 | skipped / skipped · 981 |

## Open or unexpected checks

Matching messages are grouped. The raw JSON retains each width and solver profile.

| Case | Builds | Reason |
| --- | --- | --- |
| FirstNegative | FaultB | skipped: loop measure does not decrease at Algorithms::FirstNegative IL_0002 |
| InitialZeros | FaultB | skipped: loop measure does not decrease at Algorithms::InitialZeros IL_0002 |
| FirstTurnDown | Release | skipped: the 12000 ms --budget ended before this check finished |
| CommonEnd | Release | skipped: the 12000 ms --budget ended before this check finished |
| AlternatingSigns | Release | skipped: the 12000 ms --budget ended before this check finished |
| MissingSlot | Release | skipped: the 12000 ms --budget ended before this check finished |
| DisjointNeighbors | Release | skipped: the 12000 ms --budget ended before this check finished |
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
