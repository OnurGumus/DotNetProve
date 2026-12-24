# Follow-up after extending node induction

Each pair shows 32-bit then 64-bit verdicts. An expired budget or missing width leaves that check unresolved. Runtime counts are independent of proof verdicts.

## Verdicts

| Case | Original | Faulty | Runtime checks | Faulty failures | First runtime witness |
| --- | --- | --- | ---: | ---: | --- |
| FirstRepeat | proved / proved | refuted / refuted | 3282 | 1778 | `[0,-1]` |
| LastMin | proved / proved | refuted / refuted | 3282 | 2481 | `[-1,-1]` |
| DescendingCut | proved / proved | refuted / refuted | 1089 | 261 | `[-1], -1` |
| Valley | proved / proved | refuted / refuted | 3282 | 2807 | `[-1,0]` |
| LastZero | proved / proved | refuted / refuted | 3282 | 127 | `[0]` |
| Palindrome | proved / proved | refuted / refuted | 3282 | 78 | `[-1,0]` |
| CommonPrefix | proved / proved | refuted / refuted | 14641 | 6834 | `[-1], [0]` |
| AllEven | proved / proved | refuted / refuted | 3282 | 247 | `[1]` |
| RotateLeft | proved / proved | refuted / refuted | 65 | 63 | `length 2` |
| ReverseTail | proved / proved | refuted / refuted | 65 | 63 | `length 2` |
| RemoveFirst | proved / proved | refuted / refuted | 65 | 64 | `length 1` |
| ContainsTree | proved / proved | refuted / refuted | 30201 | 5152 | `1.0.., 0` |
| FloorMean | proved / proved | refuted / refuted | 81 | 72 | `-2147483648, -2147483647` |
| UnsignedDistance | proved / proved | refuted / refuted | 81 | 32 | `-2147483648, -2147483647` |
| Overlap | proved / proved | refuted / refuted | 6561 | 489 | `-2147483648, -2147483648, -2147483648, -2147483648` |
| ClampEitherOrder | proved / proved | refuted / refuted | 729 | 168 | `-2, -2147483648, -2147483647` |

## Spec size

Counts use the original proof file. Statements count semicolons in each spec body.

| Case | Assumptions | Statements |
| --- | ---: | ---: |
| FirstRepeat | 0 | 2 |
| LastMin | 0 | 3 |
| DescendingCut | 1 | 3 |
| Valley | 0 | 3 |
| LastZero | 0 | 2 |
| Palindrome | 0 | 1 |
| CommonPrefix | 0 | 2 |
| AllEven | 0 | 1 |
| RotateLeft | 1 | 3 |
| ReverseTail | 1 | 3 |
| RemoveFirst | 1 | 3 |
| ContainsTree | 1 | 3 |
| FloorMean | 0 | 3 |
| UnsignedDistance | 0 | 2 |
| Overlap | 0 | 1 |
| ClampEitherOrder | 0 | 4 |
